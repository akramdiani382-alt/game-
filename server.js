/* =============================================================================
 *  THE BACKROOMS — LEVEL 0  ::  MOBILE CO-OP HORROR
 *  server.js  —  Node.js http + ws  (no other dependencies)
 * =============================================================================
 *
 *  HOW TO DEPLOY ON GLITCH.COM  (free, ~2 minutes)
 *  -----------------------------------------------------------------------
 *   1. Go to https://glitch.com and sign in (free account).
 *   2. Click "New Project"  ->  "glitch-hello-node"  (or "Create empty project").
 *   3. Open server.js in the Glitch editor and REPLACE its whole contents
 *      with this file.
 *   4. Create / open index.html and REPLACE its whole contents with the
 *      provided index.html.   (It must sit next to server.js in the project
 *      root — the server reads it from __dirname.)
 *   5. Open package.json and REPLACE it with the provided package.json
 *      (it only needs:  "dependencies": { "ws": "^8.18.0" }  and
 *       "scripts": { "start": "node server.js" }).
 *   6. Glitch auto-installs `ws` and restarts the server. Watch the "Logs"
 *      panel until you see:  "BACKROOMS SERVER LISTENING ON PORT 3000".
 *   7. Click "Share" -> "Live site" -> copy the URL (e.g. https://xxxx.glitch.me).
 *   8. Send that URL to your friends. Everyone opens it in their PHONE browser,
 *      types the SAME ROOM CODE, and presses JOIN. You are now in the same
 *      maze, with the same monsters, and you can see and hear each other.
 *
 *  NOTE: free Glitch projects sleep after ~5 min of inactivity; the first
 *  load after sleeping takes a few seconds to wake up. That is normal.
 *
 * -----------------------------------------------------------------------------
 *  ARCHITECTURE
 *  -----------------------------------------------------------------------
 *   - One http server serves index.html (so a single Glitch project hosts
 *     both the client and the realtime backend).
 *   - A `ws` WebSocketServer is attached to the same http server, so the
 *     client simply connects to  wss://<same-host>/  — no extra port.
 *   - Rooms are keyed by room code. The code is hashed into a 32-bit SEED and
 *     the maze is generated deterministically from it, so every player in the
 *     room walks the exact same infinite maze without transferring any
 *     geometry over the wire.
 *   - ENTITIES ARE FULLY SERVER-AUTHORITATIVE. The server runs the same maze
 *     generator, does its own BFS pathfinding and line-of-sight, applies the
 *     damage, and broadcasts entity transforms at 20 Hz. Clients only render
 *     and interpolate them. (If the server is unreachable the client falls
 *     back to an offline single-player simulation of the same rules.)
 *   - Player movement is client-authoritative (friendly co-op game) and is
 *     relayed at 20 Hz along with name / flashlight / crouch / health.
 * ===========================================================================*/

'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;

/* =============================================================================
 *  SECTION 1 — SHARED WORLD GENERATION
 *  ---------------------------------------------------------------------------
 *  !! This block is duplicated VERBATIM inside index.html. If you change a
 *  !! number here you MUST change it there too, or clients and server will
 *  !! disagree about where the walls are.
 * ===========================================================================*/

const CHUNK = 16;    // tiles per chunk edge (16 x 16 as specified)
const TILE = 3.0;    // world units (metres) per tile
const WALL_H = 3.2;  // wall / ceiling height

/** Deterministic 32-bit spatial hash. Stable across Node and every browser. */
function hash2(seed, x, y) {
  let h = (seed | 0) ^ 0x9e3779b9;
  h = Math.imul(h ^ (x | 0), 0x85ebca6b);
  h = Math.imul(h ^ (y | 0), 0xc2b2ae35);
  h ^= h >>> 15;
  h = Math.imul(h, 0x2545f491);
  h ^= h >>> 13;
  return h >>> 0;
}

/** Tiny fast PRNG seeded by an integer. */
function mulberry32(a) {
  let s = a | 0;
  return function () {
    s = (s + 0x6d2b79f5) | 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** FNV-1a: turns a room code string into the world seed. */
function strSeed(str) {
  let h = 2166136261 >>> 0;
  const s = String(str).toUpperCase();
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619);
  }
  return h >>> 0;
}

/**
 * Generate one 16x16 chunk of Level 0.
 *
 * Layout rules (these are what make it stitch together infinitely):
 *   - tiles with BOTH local coords odd  -> maze cell, always floor
 *   - tiles with BOTH local coords even -> structural pillar, always wall
 *   - tiles with exactly one even coord -> a wall that MAY be carved open
 *   - internal walls are carved by a recursive backtracker (a perfect maze
 *     spanning all 8x8 cells of the chunk, so the chunk is always internally
 *     connected), then lightly "braided" so it feels endless rather than
 *     puzzle-like.
 *   - the WEST (local x=0) and NORTH (local z=0) borders are carved purely
 *     from a hash of GLOBAL coordinates, so the chunk on the other side
 *     computes the exact same doorways. Each border is guaranteed at least
 *     one opening => the infinite world is always fully connected.
 *   - occasionally the chunk gets an open hall (big liminal room) with
 *     support pillars left standing on a 4-tile lattice.
 */
function genChunk(seed, cx, cz) {
  const S = CHUNK;
  const grid = new Uint8Array(S * S); // 1 = wall, 0 = floor
  for (let z = 0; z < S; z++) {
    for (let x = 0; x < S; x++) {
      grid[z * S + x] = (x & 1) === 1 && (z & 1) === 1 ? 0 : 1;
    }
  }

  const rnd = mulberry32(hash2(seed, cx, cz));
  const N = S >> 1; // 8 x 8 maze cells per chunk
  const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1]];

  // ---- recursive backtracker over this chunk's own cells -------------------
  const visited = new Uint8Array(N * N);
  let si = (rnd() * N) | 0, sj = (rnd() * N) | 0;
  visited[sj * N + si] = 1;
  const stack = [[si, sj]];
  while (stack.length) {
    const cur = stack[stack.length - 1];
    const i = cur[0], j = cur[1];
    const opts = [];
    for (let d = 0; d < 4; d++) {
      const ni = i + DIRS[d][0], nj = j + DIRS[d][1];
      if (ni < 0 || nj < 0 || ni >= N || nj >= N) continue;
      if (visited[nj * N + ni]) continue;
      opts.push(d);
    }
    if (opts.length === 0) { stack.pop(); continue; }
    const d = opts[(rnd() * opts.length) | 0];
    const ni = i + DIRS[d][0], nj = j + DIRS[d][1];
    grid[(j * 2 + 1 + DIRS[d][1]) * S + (i * 2 + 1 + DIRS[d][0])] = 0;
    visited[nj * N + ni] = 1;
    stack.push([ni, nj]);
  }

  // ---- braid: punch a few extra holes so corridors loop ---------------------
  for (let j = 0; j < N; j++) {
    for (let i = 0; i < N; i++) {
      if (i < N - 1 && rnd() < 0.11) grid[(j * 2 + 1) * S + (i * 2 + 2)] = 0;
      if (j < N - 1 && rnd() < 0.11) grid[(j * 2 + 2) * S + (i * 2 + 1)] = 0;
    }
  }

  // ---- shared borders, hashed on global coords -----------------------------
  let openW = 0, bestW = 1, bestWv = 0xffffffff;
  for (let j = 0; j < N; j++) {
    const lz = j * 2 + 1;
    const h = hash2(seed ^ 0x517cc1b7, cx * S, cz * S + lz);
    if (h % 1000 < 455) { grid[lz * S] = 0; openW++; }
    if (h < bestWv) { bestWv = h; bestW = lz; }
  }
  if (openW === 0) grid[bestW * S] = 0;

  let openN = 0, bestN = 1, bestNv = 0xffffffff;
  for (let i = 0; i < N; i++) {
    const lx = i * 2 + 1;
    const h = hash2(seed ^ 0x2545f491, cx * S + lx, cz * S);
    if (h % 1000 < 455) { grid[lx] = 0; openN++; }
    if (h < bestNv) { bestNv = h; bestN = lx; }
  }
  if (openN === 0) grid[bestN] = 0;

  // ---- occasional open hall -------------------------------------------------
  if (rnd() < 0.24) {
    const w = 5 + ((rnd() * 6) | 0);
    const d = 5 + ((rnd() * 6) | 0);
    const ox = 1 + ((rnd() * Math.max(1, S - w - 1)) | 0);
    const oz = 1 + ((rnd() * Math.max(1, S - d - 1)) | 0);
    for (let z = oz; z < Math.min(S, oz + d); z++) {
      for (let x = ox; x < Math.min(S, ox + w); x++) {
        const gx = cx * S + x, gz = cz * S + z;
        // keep office support columns on a 4-tile lattice
        grid[z * S + x] = ((gx & 3) === 0 && (gz & 3) === 0) ? 1 : 0;
      }
    }
  }

  // ---- ceiling fluorescents: lattice of 4, some dead, some flickering ------
  const lights = [];
  for (let z = 0; z < S; z++) {
    for (let x = 0; x < S; x++) {
      const gx = cx * S + x, gz = cz * S + z;
      if ((gx & 3) !== 1 || (gz & 3) !== 1) continue;
      if (grid[z * S + x] === 1) continue;
      const h = hash2(seed ^ 0x1bada55, gx, gz);
      const r = h % 1000;
      lights.push({
        x: gx, z: gz,
        dead: r < 110,                  // 11% burnt out -> pools of darkness
        flicker: r >= 110 && r < 390,   // 28% flicker
        phase: (h >>> 10) % 1000 / 1000
      });
    }
  }

  return { grid, lights };
}

/** Infinite world with a chunk cache + collision / line-of-sight helpers. */
class World {
  constructor(seed) {
    this.seed = seed | 0;
    this.chunks = new Map();
  }
  chunk(cx, cz) {
    const key = cx + ',' + cz;
    let c = this.chunks.get(key);
    if (!c) {
      if (this.chunks.size > 4096) this.chunks.clear(); // keep memory bounded
      c = genChunk(this.seed, cx, cz);
      this.chunks.set(key, c);
    }
    return c;
  }
  /** tile coords -> true if solid */
  isWall(tx, tz) {
    const cx = Math.floor(tx / CHUNK), cz = Math.floor(tz / CHUNK);
    const c = this.chunk(cx, cz);
    return c.grid[(tz - cz * CHUNK) * CHUNK + (tx - cx * CHUNK)] === 1;
  }
  /** world coords -> true if inside a wall */
  solidAt(x, z) {
    return this.isWall(Math.floor(x / TILE), Math.floor(z / TILE));
  }
  /** axis-aligned body of radius r overlapping any wall tile? */
  blocked(x, z, r) {
    const x0 = Math.floor((x - r) / TILE), x1 = Math.floor((x + r) / TILE);
    const z0 = Math.floor((z - r) / TILE), z1 = Math.floor((z + r) / TILE);
    for (let tz = z0; tz <= z1; tz++) {
      for (let tx = x0; tx <= x1; tx++) if (this.isWall(tx, tz)) return true;
    }
    return false;
  }
  /** sampled ray between two world points */
  lineOfSight(ax, az, bx, bz, maxD) {
    const dx = bx - ax, dz = bz - az;
    const dist = Math.sqrt(dx * dx + dz * dz);
    if (maxD && dist > maxD) return false;
    const steps = Math.max(2, Math.ceil(dist / 0.55));
    for (let i = 1; i < steps; i++) {
      const t = i / steps;
      if (this.solidAt(ax + dx * t, az + dz * t)) return false;
    }
    return true;
  }
  /** how lit is this spot? 0 = pitch black, 1 = under a working fluorescent */
  lightAt(x, z) {
    const tx = Math.floor(x / TILE), tz = Math.floor(z / TILE);
    let best = 0;
    for (let dz = -2; dz <= 2; dz++) {
      for (let dx = -2; dx <= 2; dx++) {
        const gx = tx + dx, gz = tz + dz;
        if ((gx & 3) !== 1 || (gz & 3) !== 1) continue;
        if (this.isWall(gx, gz)) continue;
        if (hash2(this.seed ^ 0x1bada55, gx, gz) % 1000 < 110) continue; // dead
        const d = Math.hypot(dx, dz);
        best = Math.max(best, Math.max(0, 1 - d / 3.2));
      }
    }
    return best;
  }
  /** nearest walkable tile centre to a world position (spiral search) */
  /** Best-lit walkable tile near the origin — used as the room spawn. */
  litSpawn() {
    let best = null, score = -1;
    for (let tz = 0; tz < 26; tz++) {
      for (let tx = 0; tx < 26; tx++) {
        if (this.isWall(tx, tz)) continue;
        const x = (tx + 0.5) * TILE, z = (tz + 0.5) * TILE;
        const s = this.lightAt(x, z) * 10 - Math.hypot(tx, tz) * 0.09;
        if (s > score) { score = s; best = { x, z }; }
      }
    }
    return best || this.nearestFloor(1.5 * TILE, 1.5 * TILE);
  }
  nearestFloor(x, z) {
    const tx = Math.floor(x / TILE), tz = Math.floor(z / TILE);
    for (let r = 0; r < 24; r++) {
      for (let dz = -r; dz <= r; dz++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.max(Math.abs(dx), Math.abs(dz)) !== r) continue;
          if (!this.isWall(tx + dx, tz + dz)) {
            return { x: (tx + dx + 0.5) * TILE, z: (tz + dz + 0.5) * TILE };
          }
        }
      }
    }
    return { x: (tx + 0.5) * TILE, z: (tz + 0.5) * TILE };
  }
}

/* =============================================================================
 *  SECTION 2 — PATHFINDING (BFS on the tile grid, bounded window)
 * ===========================================================================*/

/**
 * Breadth-first search from one tile to another. Bounded so a monster that
 * cannot reach you never stalls the tick. Returns an array of tile coords.
 */
function findPath(world, sx, sz, gx, gz, maxNodes) {
  maxNodes = maxNodes || 1600;
  if (sx === gx && sz === gz) return [];
  if (world.isWall(gx, gz)) return null;
  const q = [[sx, sz]];
  const came = new Map();
  came.set(sx + ',' + sz, null);
  let head = 0, nodes = 0;
  const D = [[1, 0], [-1, 0], [0, 1], [0, -1]];
  while (head < q.length && nodes < maxNodes) {
    const cur = q[head++];
    nodes++;
    if (cur[0] === gx && cur[1] === gz) {
      const out = [];
      let k = gx + ',' + gz;
      while (k) {
        const parts = k.split(',');
        out.push([+parts[0], +parts[1]]);
        k = came.get(k);
      }
      out.reverse();
      out.shift(); // drop the tile we are standing on
      return out;
    }
    for (let i = 0; i < 4; i++) {
      const nx = cur[0] + D[i][0], nz = cur[1] + D[i][1];
      const key = nx + ',' + nz;
      if (came.has(key)) continue;
      if (world.isWall(nx, nz)) continue;
      came.set(key, cur[0] + ',' + cur[1]);
      q.push([nx, nz]);
    }
  }
  return null;
}

/* =============================================================================
 *  SECTION 3 — ENTITY AI
 *  State machine:  patrol -> investigate -> chase -> lose -> patrol
 * ===========================================================================*/

const ENTITY_DEFS = {
  // "The Smiler" — slow stalker that lives in the dark corridors.
  // Hangs back, slows to a crawl while you are looking straight at it,
  // and commits to the hunt once your sanity breaks.
  smiler: {
    patrolSpeed: 1.05, investigateSpeed: 1.7, chaseSpeed: 2.6,
    sight: 26, hearing: 13, reach: 1.45, damage: 14, hitCooldown: 1.1,
    loseAfter: 5.0, radius: 0.45
  },
  // "The Hound" — fast four-legged chaser. Spawns when somebody lingers too
  // long in one area. Faster than a sprint, but genuinely loses you when you
  // break line of sight.
  hound: {
    patrolSpeed: 2.2, investigateSpeed: 3.6, chaseSpeed: 6.1,
    sight: 30, hearing: 20, reach: 1.55, damage: 20, hitCooldown: 0.85,
    loseAfter: 1.4, radius: 0.5
  }
};

let ENTITY_ID = 1;

function makeEntity(type, x, z) {
  return {
    id: 'e' + (ENTITY_ID++),
    type,
    x, z, yaw: 0,
    state: 'patrol',
    targetId: null,
    lastSeen: null,     // {x,z} last confirmed player position
    lastSeenAt: 0,      // timestamp
    path: null,
    pathAt: 0,
    goal: null,
    hitAt: 0,
    bornAt: Date.now() / 1000,
    speedNow: 0
  };
}

/** Pick a floor tile `minD`..`maxD` away from `(ox,oz)`, preferring unseen spots. */
function pickSpawn(world, ox, oz, minD, maxD, players) {
  for (let attempt = 0; attempt < 48; attempt++) {
    const a = Math.random() * Math.PI * 2;
    const d = minD + Math.random() * (maxD - minD);
    const x = ox + Math.cos(a) * d, z = oz + Math.sin(a) * d;
    if (world.solidAt(x, z)) continue;
    let seen = false;
    for (const p of players) {
      if (p.down || p.dead) continue;
      if (world.lineOfSight(p.x, p.z, x, z, 34)) { seen = true; break; }
    }
    if (seen) continue;
    const f = world.nearestFloor(x, z);
    return f;
  }
  return world.nearestFloor(ox + (Math.random() - 0.5) * maxD, oz + (Math.random() - 0.5) * maxD);
}

/** Is the entity inside somebody's view cone (used for the Smiler's freeze)? */
function isObserved(world, e, players) {
  for (const p of players) {
    if (p.down || p.dead) continue;
    const dx = e.x - p.x, dz = e.z - p.z;
    const d = Math.hypot(dx, dz);
    if (d > 22 || d < 0.01) continue;
    // player's forward vector from yaw (same convention as the client camera)
    const fx = -Math.sin(p.yaw), fz = -Math.cos(p.yaw);
    const dot = (dx / d) * fx + (dz / d) * fz;
    if (dot > 0.72 && world.lineOfSight(p.x, p.z, e.x, e.z, 22)) return true;
  }
  return false;
}

/** Nearest player this entity can actually perceive (sight cone + hearing). */
function perceive(world, e, players, def) {
  let best = null, bestD = Infinity;
  for (const p of players) {
    if (p.dead) continue;
    const d = Math.hypot(p.x - e.x, p.z - e.z);
    if (d > def.sight + 10) continue;
    // sprinting, shouting and flashlights make you much easier to find
    let range = def.hearing;
    if (p.sprint) range = Math.max(range, def.hearing * 1.6);
    if (p.flash) range = Math.max(range, def.sight);
    const canSee = d < def.sight && world.lineOfSight(p.x, p.z, e.x, e.z, def.sight);
    const canHear = d < range && world.lineOfSight(p.x, p.z, e.x, e.z, range + 4);
    if (!canSee && !canHear) continue;
    // downed players are irresistible bait
    const score = d * (p.down ? 0.55 : 1);
    if (score < bestD) { bestD = score; best = { p, d, canSee }; }
  }
  return best;
}

function updateEntity(room, e, dt, now) {
  const def = ENTITY_DEFS[e.type];
  const world = room.world;
  const players = [...room.players.values()].filter(p => p.joined);
  if (players.length === 0) return;

  const seen = perceive(world, e, players, def);
  const target = e.targetId ? room.players.get(e.targetId) : null;

  /* ---------------- state transitions ------------------------------------ */
  if (seen) {
    const p = seen.p;
    // Smiler only fully commits when you are close, insane, or it already saw you
    const commit = e.type === 'hound' ||
      seen.d < 11 || p.sanity < 48 || e.state === 'chase' || p.down;
    e.lastSeen = { x: p.x, z: p.z };
    e.lastSeenAt = now;
    e.targetId = p.id;
    e.state = commit ? 'chase' : 'investigate';
  } else if (e.state === 'chase') {
    if (now - e.lastSeenAt > def.loseAfter) e.state = 'lose';
  } else if (e.state === 'investigate') {
    if (now - e.lastSeenAt > def.loseAfter + 6) e.state = 'lose';
  }

  if (e.state === 'lose') {
    // head for the last known position, then give up
    if (!e.lastSeen || Math.hypot(e.x - e.lastSeen.x, e.z - e.lastSeen.z) < 2.0 ||
        now - e.lastSeenAt > def.loseAfter + 12) {
      e.state = 'patrol';
      e.targetId = null;
      e.goal = null;
      e.path = null;
    }
  }

  /* ---------------- choose a goal ---------------------------------------- */
  let goal = null, speed = def.patrolSpeed;
  if (e.state === 'chase' && target) {
    goal = { x: target.x, z: target.z };
    speed = def.chaseSpeed;
  } else if ((e.state === 'investigate' || e.state === 'lose') && e.lastSeen) {
    goal = e.lastSeen;
    speed = def.investigateSpeed;
  } else {
    // patrol: wander toward a random floor tile, biased toward the players
    if (!e.goal || Math.hypot(e.x - e.goal.x, e.z - e.goal.z) < 1.6 || now - e.pathAt > 12) {
      const anchor = players[(Math.random() * players.length) | 0];
      const a = Math.random() * Math.PI * 2;
      const d = 14 + Math.random() * 26;
      e.goal = world.nearestFloor(anchor.x + Math.cos(a) * d, anchor.z + Math.sin(a) * d);
      e.path = null;
    }
    goal = e.goal;
  }
  if (!goal) return;

  // The Smiler barely moves while a survivor is staring right at it.
  if (e.type === 'smiler' && e.state !== 'chase' && isObserved(world, e, players)) speed *= 0.18;
  if (e.type === 'smiler' && e.state === 'chase' && isObserved(world, e, players)) speed *= 0.78;

  /* ---------------- path & movement -------------------------------------- */
  const etx = Math.floor(e.x / TILE), etz = Math.floor(e.z / TILE);
  const gtx = Math.floor(goal.x / TILE), gtz = Math.floor(goal.z / TILE);
  const needPath = !e.path || e.path.length === 0 || now - e.pathAt > 0.45 ||
    (e.pathGoal && (e.pathGoal[0] !== gtx || e.pathGoal[1] !== gtz));
  if (needPath) {
    e.path = findPath(world, etx, etz, gtx, gtz, e.state === 'chase' ? 2200 : 1200);
    e.pathAt = now;
    e.pathGoal = [gtx, gtz];
    if (!e.path) { e.goal = null; }
  }

  let aimX, aimZ;
  if (e.path && e.path.length) {
    const nxt = e.path[0];
    aimX = (nxt[0] + 0.5) * TILE;
    aimZ = (nxt[1] + 0.5) * TILE;
    if (Math.hypot(e.x - aimX, e.z - aimZ) < 0.45) e.path.shift();
  } else {
    aimX = goal.x; aimZ = goal.z;
  }

  const dx = aimX - e.x, dz = aimZ - e.z;
  const len = Math.hypot(dx, dz) || 1;
  const step = speed * dt;
  let nx = e.x + (dx / len) * step;
  let nz = e.z + (dz / len) * step;
  // slide along walls instead of sticking to them
  if (world.blocked(nx, e.z, def.radius)) nx = e.x;
  if (world.blocked(e.x, nz, def.radius)) nz = e.z;
  if (!world.blocked(nx, nz, def.radius)) { e.x = nx; e.z = nz; }

  e.speedNow = speed;
  const wantYaw = Math.atan2(dx, dz);
  let diff = wantYaw - e.yaw;
  while (diff > Math.PI) diff -= Math.PI * 2;
  while (diff < -Math.PI) diff += Math.PI * 2;
  e.yaw += diff * Math.min(1, dt * 6);

  /* ---------------- contact damage ---------------------------------------- */
  for (const p of players) {
    if (p.dead) continue;
    const d = Math.hypot(p.x - e.x, p.z - e.z);
    if (d < def.reach && now - e.hitAt > def.hitCooldown) {
      e.hitAt = now;
      damagePlayer(room, p, def.damage, e.type);
      break;
    }
  }
}

/* =============================================================================
 *  SECTION 4 — ROOMS
 * ===========================================================================*/

const TICK_HZ = 20;
const TICK_MS = 1000 / TICK_HZ;
const MAX_PLAYERS = 12;
const REVIVE_TIME = 3.0;     // seconds a teammate must stand next to you
const REVIVE_RANGE = 2.6;    // metres
const BLEEDOUT_TIME = 45;    // seconds downed before you actually die
const RESPAWN_TIME = 10;     // seconds dead before you come back

const rooms = new Map();

class Room {
  constructor(code) {
    this.code = code;
    this.seed = strSeed(code);
    this.world = new World(this.seed);
    this.players = new Map();
    this.entities = [];
    this.lastTick = Date.now();
    this.spawn = this.world.litSpawn();
    this.nextSmilerCheck = 0;
    this.directorAt = 0;
  }

  broadcast(obj, exceptId) {
    const msg = JSON.stringify(obj);
    for (const p of this.players.values()) {
      if (exceptId && p.id === exceptId) continue;
      if (p.ws.readyState === 1) {
        try { p.ws.send(msg); } catch (err) { /* socket died mid-send */ }
      }
    }
  }

  /** New arrivals drop in next to a living friend when possible. */
  spawnPointFor(player) {
    const mates = [...this.players.values()].filter(
      p => p.joined && !p.dead && !p.down && p.id !== (player && player.id)
    );
    if (mates.length) {
      const m = mates[(Math.random() * mates.length) | 0];
      const f = this.world.nearestFloor(
        m.x + (Math.random() - 0.5) * 4, m.z + (Math.random() - 0.5) * 4
      );
      return f;
    }
    return { x: this.spawn.x, z: this.spawn.z };
  }

  alive() {
    return [...this.players.values()].filter(p => p.joined && !p.dead && !p.down);
  }

  /** Keep the right number of monsters alive and near (but not on top of) players. */
  manageEntities(now) {
    const players = [...this.players.values()].filter(p => p.joined);
    if (!players.length) { this.entities.length = 0; return; }

    const smilers = this.entities.filter(e => e.type === 'smiler');
    const hounds = this.entities.filter(e => e.type === 'hound');
    const wantSmilers = Math.min(3, 1 + Math.floor(players.length / 2));

    // --- spawn / despawn smilers -------------------------------------------
    if (smilers.length < wantSmilers && now > this.nextSmilerCheck) {
      this.nextSmilerCheck = now + 6;
      const anchor = players[(Math.random() * players.length) | 0];
      const s = pickSpawn(this.world, anchor.x, anchor.z, 26, 48, players);
      this.entities.push(makeEntity('smiler', s.x, s.z));
    }
    for (const e of this.entities) {
      let minD = Infinity;
      for (const p of players) minD = Math.min(minD, Math.hypot(p.x - e.x, p.z - e.z));
      e._minD = minD;
    }
    this.entities = this.entities.filter(e => {
      if (e.type === 'hound') {
        // hounds are temporary: they give up and leave
        if (e._minD > 95) return false;
        if (now - e.bornAt > 150 && e.state !== 'chase') return false;
      } else if (e._minD > 130) return false;
      return true;
    });

    // --- hounds spawn when somebody camps ----------------------------------
    for (const p of players) {
      if (p.dead) { p.linger = 0; continue; }
      if (!p.lingerAnchor) p.lingerAnchor = { x: p.x, z: p.z };
      if (Math.hypot(p.x - p.lingerAnchor.x, p.z - p.lingerAnchor.z) > 17) {
        p.lingerAnchor = { x: p.x, z: p.z };
        p.linger = 0;
      } else {
        p.linger = (p.linger || 0) + 1 / TICK_HZ;
      }
      if (p.linger > 42 && hounds.length < 2) {
        p.linger = -20; // grace period before another one can come
        const s = pickSpawn(this.world, p.x, p.z, 18, 30, players);
        const h = makeEntity('hound', s.x, s.z);
        h.state = 'investigate';
        h.lastSeen = { x: p.x, z: p.z };
        h.lastSeenAt = now;
        h.targetId = p.id;
        this.entities.push(h);
        this.broadcast({ t: 'ev', k: 'howl', x: s.x, z: s.z });
      }
    }

    // --- director: nobody should ever feel safe for too long ---------------
    if (now - this.directorAt > 25) {
      this.directorAt = now;
      for (const e of this.entities) {
        if (e.type === 'smiler' && e.state === 'patrol' && e._minD > 70) {
          const anchor = players[(Math.random() * players.length) | 0];
          const s = pickSpawn(this.world, anchor.x, anchor.z, 25, 40, players);
          e.x = s.x; e.z = s.z; e.path = null; e.goal = null;
        }
      }
    }
  }

  tick() {
    const nowMs = Date.now();
    let dt = (nowMs - this.lastTick) / 1000;
    this.lastTick = nowMs;
    if (dt > 0.25) dt = 0.25;        // ignore huge stalls (Glitch waking up)
    const now = nowMs / 1000;

    this.manageEntities(now);
    for (const e of this.entities) updateEntity(this, e, dt, now);

    /* ---- downed / revive / respawn bookkeeping ---------------------------- */
    const alive = this.alive();
    for (const p of this.players.values()) {
      if (!p.joined) continue;

      if (p.down) {
        // any living teammate standing close enough makes progress
        let helper = null;
        for (const o of alive) {
          if (o.id === p.id) continue;
          if (Math.hypot(o.x - p.x, o.z - p.z) < REVIVE_RANGE && o.reviving === p.id) {
            helper = o; break;
          }
        }
        if (helper) {
          p.revive = Math.min(REVIVE_TIME, (p.revive || 0) + dt);
          if (p.revive >= REVIVE_TIME) {
            p.down = false; p.revive = 0; p.hp = 55; p.bleed = 0;
            this.broadcast({ t: 'ev', k: 'revived', id: p.id, by: helper.name });
            this.send(p, { t: 'ev', k: 'youup' });
          }
        } else {
          p.revive = Math.max(0, (p.revive || 0) - dt * 0.6);
        }
        p.bleed = (p.bleed || 0) + dt;
        if (p.bleed > BLEEDOUT_TIME) { p.down = false; this.killPlayer(p); }
      } else if (p.dead) {
        p.respawn -= dt;
        if (p.respawn <= 0) {
          const s = this.spawnPointFor(p);
          p.dead = false; p.hp = 100; p.x = s.x; p.z = s.z; p.bleed = 0;
          this.send(p, { t: 'ev', k: 'respawn', x: s.x, z: s.z });
          this.broadcast({ t: 'sys', m: p.name + ' crawled back out of the walls.' });
        }
      } else {
        // slow natural regeneration so a long run is survivable
        p.hp = Math.min(100, p.hp + dt * 0.7);
      }
    }

    /* ---- 20 Hz state broadcast -------------------------------------------- */
    const P = [];
    for (const p of this.players.values()) {
      if (!p.joined) continue;
      P.push({
        i: p.id, n: p.name,
        x: r2(p.x), y: r2(p.y), z: r2(p.z),
        a: r2(p.yaw),
        f: p.flash ? 1 : 0, c: p.crouch ? 1 : 0, s: p.sprint ? 1 : 0,
        h: Math.round(p.hp),
        d: p.down ? 1 : 0, k: p.dead ? 1 : 0,
        r: p.down ? Math.round((p.revive || 0) / REVIVE_TIME * 100) : 0,
        w: p.dead ? Math.max(0, Math.ceil(p.respawn)) : 0
      });
    }
    const E = this.entities.map(e => ({
      i: e.id, t: e.type === 'hound' ? 1 : 0,
      x: r2(e.x), z: r2(e.z), a: r2(e.yaw),
      s: e.state === 'chase' ? 2 : (e.state === 'investigate' ? 1 : 0)
    }));
    this.broadcast({ t: 's', p: P, e: E });
  }

  send(p, obj) {
    if (p.ws.readyState === 1) {
      try { p.ws.send(JSON.stringify(obj)); } catch (err) { /* ignore */ }
    }
  }

  killPlayer(p) {
    p.dead = true;
    p.down = false;
    p.hp = 0;
    p.revive = 0;
    p.respawn = RESPAWN_TIME;
    this.send(p, { t: 'ev', k: 'died', wait: RESPAWN_TIME });
    this.broadcast({ t: 'sys', m: p.name + ' was taken.' });
  }
}

function r2(v) { return Math.round(v * 100) / 100; }

/** Apply damage, trigger downed state, and notify everybody. */
function damagePlayer(room, p, amount, source) {
  if (p.dead || p.down) return;
  p.hp -= amount;
  room.send(p, { t: 'ev', k: 'hurt', dmg: amount, src: source, hp: Math.max(0, p.hp) });
  if (p.hp <= 0) {
    p.hp = 0;
    const others = [...room.players.values()].filter(
      o => o.joined && o.id !== p.id && !o.dead && !o.down
    );
    if (others.length > 0) {
      // co-op: go down and wait for a friend
      p.down = true;
      p.revive = 0;
      p.bleed = 0;
      room.send(p, { t: 'ev', k: 'downed' });
      room.broadcast({ t: 'sys', m: p.name + ' is down! Hold INTERACT next to them.' });
    } else {
      room.killPlayer(p);
    }
  }
}

/* =============================================================================
 *  SECTION 5 — HTTP (serves index.html so one Glitch project does everything)
 * ===========================================================================*/

const INDEX_PATH = path.join(__dirname, 'index.html');
let indexCache = null;
let indexMtime = 0;

function readIndex() {
  try {
    const st = fs.statSync(INDEX_PATH);
    if (!indexCache || st.mtimeMs !== indexMtime) {
      indexCache = fs.readFileSync(INDEX_PATH);
      indexMtime = st.mtimeMs;
    }
    return indexCache;
  } catch (err) {
    return null;
  }
}

const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];

  if (url === '/health' || url === '/status') {
    const info = {
      ok: true,
      uptime: Math.round(process.uptime()),
      rooms: [...rooms.values()].map(r => ({
        code: r.code, players: r.players.size, entities: r.entities.length
      }))
    };
    // CORS: the Android build is served from its own origin inside the APK,
    // so it needs permission to read this status endpoint cross-origin.
    res.writeHead(200, {
      'Content-Type': 'application/json',
      'Access-Control-Allow-Origin': '*'
    });
    res.end(JSON.stringify(info, null, 2));
    return;
  }

  if (url === '/favicon.ico') { res.writeHead(204); res.end(); return; }

  if (url === '/' || url === '/index.html') {
    const html = readIndex();
    if (!html) {
      res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('index.html not found next to server.js — paste the client file into the project root.');
      return;
    }
    res.writeHead(200, {
      'Content-Type': 'text/html; charset=utf-8',
      'Cache-Control': 'no-cache',
      'X-Content-Type-Options': 'nosniff'
    });
    res.end(html);
    return;
  }

  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('404');
});

/* =============================================================================
 *  SECTION 6 — WEBSOCKETS
 * ===========================================================================*/

const wss = new WebSocketServer({ server, perMessageDeflate: false, maxPayload: 16 * 1024 });

let PLAYER_ID = 1;

function cleanName(s) {
  return String(s || '').replace(/[^\w \-.!?]/g, '').trim().slice(0, 14) || 'SURVIVOR';
}
function cleanRoom(s) {
  return String(s || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 10) || 'LOBBY';
}
function cleanChat(s) {
  // eslint-disable-next-line no-control-regex
  return String(s || '').replace(/[\u0000-\u001f\u007f]/g, ' ').trim().slice(0, 160);
}

wss.on('connection', (ws, req) => {
  const player = {
    id: 'p' + (PLAYER_ID++),
    ws,
    joined: false,
    room: null,
    name: 'SURVIVOR',
    x: 0, y: 1.65, z: 0, yaw: 0,
    hp: 100, sanity: 100,
    flash: false, crouch: false, sprint: false,
    down: false, dead: false, revive: 0, bleed: 0, respawn: 0,
    reviving: null,
    linger: 0, lingerAnchor: null,
    alive: true,
    lastMsg: 0, msgBudget: 0
  };
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });

  ws.on('message', (raw) => {
    let m;
    try { m = JSON.parse(raw.toString()); } catch (err) { return; }
    if (!m || typeof m.t !== 'string') return;

    /* ---- JOIN ----------------------------------------------------------- */
    if (m.t === 'j') {
      if (player.joined) return;
      const code = cleanRoom(m.room);
      let room = rooms.get(code);
      if (!room) {
        room = new Room(code);
        rooms.set(code, room);
        console.log('[room] created ' + code + ' (seed ' + room.seed + ')');
      }
      if (room.players.size >= MAX_PLAYERS) {
        try { ws.send(JSON.stringify({ t: 'err', m: 'Room is full (max ' + MAX_PLAYERS + ').' })); } catch (e) {}
        ws.close();
        return;
      }
      player.name = cleanName(m.name);
      player.room = room;
      player.joined = true;
      const s = room.spawnPointFor(player);
      player.x = s.x; player.z = s.z;
      room.players.set(player.id, player);

      room.send(player, {
        t: 'w',
        id: player.id,
        seed: room.seed,
        room: code,
        x: s.x, z: s.z,
        tick: TICK_HZ,
        reviveTime: REVIVE_TIME,
        reviveRange: REVIVE_RANGE,
        players: [...room.players.values()].filter(p => p.joined)
          .map(p => ({ i: p.id, n: p.name }))
      });
      room.broadcast({ t: 'pj', i: player.id, n: player.name }, player.id);
      room.broadcast({ t: 'sys', m: player.name + ' entered the level.' });
      console.log('[join] ' + player.name + ' -> ' + code + ' (' + room.players.size + ' in room)');
      return;
    }

    if (!player.joined || !player.room) return;
    const room = player.room;

    /* ---- 20 Hz STATE UPDATE --------------------------------------------- */
    if (m.t === 'u') {
      if (typeof m.x === 'number' && isFinite(m.x)) player.x = m.x;
      if (typeof m.z === 'number' && isFinite(m.z)) player.z = m.z;
      if (typeof m.y === 'number' && isFinite(m.y)) player.y = m.y;
      if (typeof m.a === 'number' && isFinite(m.a)) player.yaw = m.a;
      player.flash = !!m.f;
      player.crouch = !!m.c;
      player.sprint = !!m.s;
      if (typeof m.sa === 'number') player.sanity = Math.max(0, Math.min(100, m.sa));
      player.reviving = typeof m.r === 'string' ? m.r : null;
      return;
    }

    /* ---- CHAT ------------------------------------------------------------ */
    if (m.t === 'm') {
      const now = Date.now();
      if (now - player.lastMsg < 400) return;      // simple flood guard
      player.lastMsg = now;
      const text = cleanChat(m.m);
      if (!text) return;
      room.broadcast({ t: 'm', i: player.id, n: player.name, m: text });
      return;
    }

    /* ---- PING ------------------------------------------------------------ */
    if (m.t === 'ping') {
      room.send(player, { t: 'pong', s: m.s });
      return;
    }
  });

  const leave = () => {
    const room = player.room;
    if (room && player.joined) {
      room.players.delete(player.id);
      room.broadcast({ t: 'pl', i: player.id, n: player.name });
      room.broadcast({ t: 'sys', m: player.name + ' left.' });
      console.log('[left] ' + player.name + ' <- ' + room.code + ' (' + room.players.size + ' left)');
      if (room.players.size === 0) {
        rooms.delete(room.code);
        console.log('[room] closed ' + room.code);
      }
    }
    player.joined = false;
  };

  ws.on('close', leave);
  ws.on('error', leave);
});

/* drop sockets that stopped answering (phones locking, tunnels dying, ...) */
setInterval(() => {
  wss.clients.forEach((ws) => {
    if (ws.isAlive === false) { try { ws.terminate(); } catch (e) {} return; }
    ws.isAlive = false;
    try { ws.ping(); } catch (e) {}
  });
}, 30000);

/* =============================================================================
 *  SECTION 7 — MAIN LOOP
 * ===========================================================================*/

setInterval(() => {
  for (const room of rooms.values()) {
    try { room.tick(); } catch (err) { console.error('[tick]', err); }
  }
}, TICK_MS);

server.listen(PORT, '0.0.0.0', () => {
  console.log('=============================================');
  console.log(' BACKROOMS SERVER LISTENING ON PORT ' + PORT);
  console.log(' open the Glitch "Share" URL on your phone');
  console.log('=============================================');
});

process.on('uncaughtException', (err) => {
  // Never let one bad packet take the whole lobby down.
  console.error('[uncaught]', err);
});
