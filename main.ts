// Rubik's Cube solver — Kociemba two-phase, implemented from the algorithm's principles.
// Node 22, stdlib only. Deterministic: fixed node budgets, no clock, no randomness,
// no environment reads. One run answers all instances in /input, writing /output/<id>/solution.txt.
//
// Method: phase 1 drives the cube into the subgroup G1 (all corners and edges oriented,
// UD-slice edges in the slice) using three pruning tables (twist x flip, twist x slice,
// flip x slice) with IDA*; phase 2 solves inside G1 using two pruning tables
// (corner-perm x slice-perm, UD-edge-perm x slice-perm) with IDA*. Move tables and
// pruning tables are generated at startup from the six face turns, so the repository
// ships no lookup data.

import { readdirSync, readFileSync, mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";

// ---------- Cube model ----------
// Faces U,R,F,D,L,B. Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB (0..7).
// Edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR (0..11); the four slice edges are 8..11.
const FACES = "URFDLB";
const MOVE_NAMES = ["U", "U2", "U'", "R", "R2", "R'", "F", "F2", "F'", "D", "D2", "D'", "L", "L2", "L'", "B", "B2", "B'"];
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ["URF", "UFL", "ULB", "UBR", "DFR", "DLF", "DBL", "DRB"];
const EDGE_COLOR = ["UR", "UF", "UL", "UB", "DR", "DF", "DL", "DB", "FR", "FL", "BL", "BR"];
// The six face turns as cubie permutations and orientation changes.
// A move sends the cubie at position m.cp[i] to position i, twisting it by m.co[i]
// (corners) and m.eo[i] (edges). This is the cube's own definition of its turns.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose two moves: apply a, then b.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// All 18 moves: index m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const base = BASIC[f];
  const half = composeMove(base, base);
  const prime = composeMove(half, base);
  MOVES.push(base, half, prime);
}
function inverseMove(m) {
  const p = m % 3;
  return (m - p) + (2 - p);
}
// Moves that stay inside G1: U, U2, U', D, D2, D', R2, L2, F2, B2.
const G1MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];

// ---------- Facelet string -> cubie state ----------
// Corner orientation: the slot (0 = U/D face) holding the U/D-coloured facelet.
// Edge orientation: 0 when the cubie's primary colour (U/D for UD edges, F/B for
// slice edges) sits in slot 0 of the position, else 1.
function fromFacelets(s) {
  if (typeof s !== "string" || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== "U" && s[CORNER_FACELET[i][ori]] !== "D") ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---------- Small combinatorics ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = [];
  for (let k = 0; k <= 4; k++) {
    if (k === 0) BINOM[n][k] = 1;
    else if (k > n) BINOM[n][k] = 0;
    else BINOM[n][k] = BINOM[n - 1][k] + BINOM[n - 1][k - 1];
  }
}
// Factorial-number-system unranking: idx -> permutation of 0..n-1.
function decodePerm(idx, n, out) {
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    let c = -1;
    for (let v = 0; v < n; v++) {
      if (!used[v]) {
        c++;
        if (c === d) { out[i] = v; used[v] = true; break; }
      }
    }
  }
}

// ---------- Search state (module-level, mutated in place) ----------
const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
const tCp = new Int8Array(8), tCo = new Int8Array(8), tEp = new Int8Array(12), tEo = new Int8Array(12);
function setState(c) {
  cp.set(c.cp); co.set(c.co); ep.set(c.ep); eo.set(c.eo);
}
function applyMove(m) {
  const mv = MOVES[m];
  for (let i = 0; i < 8; i++) { tCp[i] = cp[mv.cp[i]]; tCo[i] = (co[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { tEp[i] = ep[mv.ep[i]]; tEo[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2; }
  cp.set(tCp); co.set(tCo); ep.set(tEp); eo.set(tEo);
}

// ---------- Coordinates of the current state ----------
// twist: corner orientation as a base-3 number over the first 7 corners (0..2186).
// flip: edge orientation as a base-2 number over the first 11 edges (0..2047).
// slice: which 4 of the 12 positions hold slice edges, combinatorial index
// (0 when the slice edges sit in the slice positions, 494 at the far end).
// cornPerm / edgePermUD: permutations of the 8 corners / 8 UD edges (0..40319).
// slicePerm: permutation of the 4 slice edges (0..23).
function twistOf() {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function flipOf() {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function sliceOf() {
  let idx = 494, k = 0;
  for (let pos = 0; pos < 12; pos++) {
    if (ep[pos] >= 8) { idx -= BINOM[pos][k + 1]; k++; }
  }
  return idx;
}
function cornPermOf() {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function edgePermUDOf() {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function slicePermOf() {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}

// ---------- Coordinate move tables (generated at startup) ----------
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cornMove = new Uint16Array(40320 * 18);
const edgeUDMove = new Uint16Array(40320 * 18);
const slicePermMove = new Uint8Array(24 * 18);

function buildMoveTables() {
  const coA = new Array(8), coB = new Array(8);
  for (let t = 0; t < 2187; t++) {
    let rem = t, s = 0;
    for (let i = 0; i < 7; i++) { coA[i] = rem % 3; s += coA[i]; rem = (rem / 3) | 0; }
    coA[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 8; i++) coB[i] = (coA[mv.cp[i]] + mv.co[i]) % 3;
      let nt = 0;
      for (let i = 6; i >= 0; i--) nt = nt * 3 + coB[i];
      twistMove[t * 18 + m] = nt;
    }
  }
  const eoA = new Array(12), eoB = new Array(12);
  for (let f = 0; f < 2048; f++) {
    let rem = f, s = 0;
    for (let i = 0; i < 11; i++) { eoA[i] = rem % 2; s += eoA[i]; rem = (rem / 2) | 0; }
    eoA[11] = s % 2;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 12; i++) eoB[i] = (eoA[mv.ep[i]] + mv.eo[i]) % 2;
      let nf = 0;
      for (let i = 10; i >= 0; i--) nf = nf * 2 + eoB[i];
      flipMove[f * 18 + m] = nf;
    }
  }
  // Slice coordinate via 12-bit masks with exactly 4 bits set.
  for (let mask = 0; mask < 4096; mask++) {
    let pc = 0;
    for (let b = 0; b < 12; b++) if (mask & (1 << b)) pc++;
    if (pc !== 4) continue;
    let idx = 494, k = 0;
    for (let pos = 0; pos < 12; pos++) if (mask & (1 << pos)) { idx -= BINOM[pos][k + 1]; k++; }
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      let nmask = 0;
      for (let q = 0; q < 12; q++) if (mask & (1 << mv.ep[q])) nmask |= (1 << q);
      let nidx = 494;
      k = 0;
      for (let pos = 0; pos < 12; pos++) if (nmask & (1 << pos)) { nidx -= BINOM[pos][k + 1]; k++; }
      sliceMove[idx * 18 + m] = nidx;
    }
  }
  // Corner and UD-edge permutations share the same unranking.
  const pA = new Array(8), pB = new Array(8), epA = new Array(12), epB = new Array(12);
  for (let idx = 0; idx < 40320; idx++) {
    decodePerm(idx, 8, pA);
    for (let i = 0; i < 8; i++) epA[i] = pA[i];
    for (let i = 8; i < 12; i++) epA[i] = i;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 8; i++) { pB[i] = pA[mv.cp[i]]; epB[i] = epA[mv.ep[i]]; }
      let ni = 0, nj = 0;
      for (let i = 0; i < 8; i++) {
        let c = 0, d = 0;
        for (let j = i + 1; j < 8; j++) {
          if (pB[j] < pB[i]) c++;
          if (epB[j] < epB[i]) d++;
        }
        ni += c * FACT[7 - i];
        nj += d * FACT[7 - i];
      }
      cornMove[idx * 18 + m] = ni;
      edgeUDMove[idx * 18 + m] = nj;
    }
  }
  const qA = new Array(4), qB = new Array(4);
  for (let idx = 0; idx < 24; idx++) {
    decodePerm(idx, 4, qA);
    for (let i = 0; i < 8; i++) epA[i] = i;
    for (let i = 0; i < 4; i++) epA[8 + i] = 8 + qA[i];
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 8; i < 12; i++) epB[i] = epA[mv.ep[i]];
      let ni = 0;
      for (let i = 0; i < 4; i++) {
        let c = 0;
        for (let j = i + 1; j < 4; j++) if (epB[8 + j] < epB[8 + i]) c++;
        ni += c * FACT[3 - i];
      }
      slicePermMove[idx * 18 + m] = ni;
    }
  }
}

// ---------- Pruning tables (breadth-first search at startup) ----------
// One Int32 queue reused by every table; largest table needs 2187*2048 slots.
const queue = new Int32Array(2187 * 2048);
function buildPrune2(nA, nB, moveA, moveB, moveList) {
  const size = nA * nB;
  const prun = new Uint8Array(size);
  prun.fill(255);
  let head = 0, tail = 0;
  prun[0] = 0;
  queue[tail++] = 0;
  const nMoves = moveList.length;
  while (head < tail) {
    const cur = queue[head++];
    const d = prun[cur] + 1;
    const a = (cur / nB) | 0;
    const b = cur - a * nB;
    const aBase = a * 18, bBase = b * 18;
    for (let k = 0; k < nMoves; k++) {
      const m = moveList[k];
      const ni = moveA[aBase + m] * nB + moveB[bBase + m];
      if (prun[ni] === 255) { prun[ni] = d; queue[tail++] = ni; }
    }
  }
  return prun;
}

let twistFlipPrun, twistSlicePrun, flipSlicePrun, cornSlicePrun, edgeSlicePrun;
function buildPruneTables() {
  twistFlipPrun = buildPrune2(2187, 2048, twistMove, flipMove, ALL18);
  twistSlicePrun = buildPrune2(2187, 495, twistMove, sliceMove, ALL18);
  flipSlicePrun = buildPrune2(2048, 495, flipMove, sliceMove, ALL18);
  cornSlicePrun = buildPrune2(40320, 24, cornMove, slicePermMove, G1MOVES);
  edgeSlicePrun = buildPrune2(40320, 24, edgeUDMove, slicePermMove, G1MOVES);
}

// ---------- Two-phase IDA* (coordinate-based) ----------
// The search state is the coordinates themselves: phase 1 tracks (twist, flip,
// slice) and applies moves through the coordinate move tables (three lookups
// per move); phase 2 tracks (corner-perm, UD-edge-perm, slice-perm) the same
// way. The cubie state is only rebuilt (initial cube + phase-1 moves) at a
// phase-1 leaf, to read off the phase-2 coordinates there.
// Fixed node budgets make every run do the same work: the output never depends
// on timing. A budget hit aborts the current depth ladder rung, never the cube:
// the next rung retries with a larger move allowance and a fresh budget.
const BUDGET_EXCEEDED = {};
const LADDER = [20, 21, 22, 24, 30];
const NODE_BUDGETS = [8000000, 4000000, 4000000, 6000000, 12000000];
const LEAF_BUDGET = 1500000;
let nodes = 0, nodeBudget = 8000000, leafStart = 0, leafHit = false;
const path1 = [], path2 = [];
let solution = null;
// Phase-1 coordinates of the current node.
let tw = 0, fl = 0, sl = 0;
// Phase-2 coordinates of the current node (set at a G1 leaf, then searched).
let cp2 = 0, ep2 = 0, sp2 = 0;
// The cube being solved (for rebuilding G1 states at phase-1 leaves).
let initialCube = null;

function phase1Bound() {
  const a = twistFlipPrun[tw * 2048 + fl];
  const b = twistSlicePrun[tw * 495 + sl];
  const c = flipSlicePrun[fl * 495 + sl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function phase2Bound() {
  const a = cornSlicePrun[cp2 * 24 + sp2];
  const b = edgeSlicePrun[ep2 * 24 + sp2];
  return a > b ? a : b;
}

function dfs2(depth, lastFace) {
  if (++nodes > nodeBudget) throw BUDGET_EXCEEDED;
  if (nodes - leafStart > LEAF_BUDGET) { leafHit = true; return false; }
  const bound = phase2Bound();
  if (bound > depth) return false;
  if (depth === 0) {
    return cp2 === 0 && ep2 === 0 && sp2 === 0;
  }
  for (let k = 0; k < G1MOVES.length; k++) {
    const m = G1MOVES[k];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    // Opposite faces commute: keep one canonical order per axis.
    if (lastFace >= 0 && (face % 3) === (lastFace % 3) && face < lastFace) continue;
    const oc = cp2, oe = ep2, os = sp2;
    cp2 = cornMove[cp2 * 18 + m];
    ep2 = edgeUDMove[ep2 * 18 + m];
    sp2 = slicePermMove[sp2 * 18 + m];
    path2.push(m);
    if (dfs2(depth - 1, face)) return true;
    path2.pop();
    cp2 = oc; ep2 = oe; sp2 = os;
    if (leafHit) return false;
  }
  return false;
}

function tryPhase2(limit) {
  const lb = phase2Bound();
  if (lb > limit) return false;
  for (let d = lb; d <= limit; d++) {
    path2.length = 0;
    leafStart = nodes;
    leafHit = false;
    if (dfs2(d, -1)) return true;
    if (leafHit) return false;
  }
  return false;
}

function dfs1(depth, lastFace, maxTotal) {
  if (++nodes > nodeBudget) throw BUDGET_EXCEEDED;
  const bound = phase1Bound();
  if (bound > depth) return false;
  if (depth === 0) {
    if (tw === 0 && fl === 0 && sl === 0) {
      // Rebuild the G1 cubie state from the initial cube + phase-1 moves,
      // and read off the phase-2 coordinates.
      setState(initialCube);
      for (let i = 0; i < path1.length; i++) applyMove(path1[i]);
      cp2 = cornPermOf();
      ep2 = edgePermUDOf();
      sp2 = slicePermOf();
      const limit2 = maxTotal - path1.length;
      if (limit2 >= 0 && tryPhase2(limit2)) {
        solution = path1.concat(path2);
        return true;
      }
    }
    return false;
  }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && (face % 3) === (lastFace % 3) && face < lastFace) continue;
    const otw = tw, ofl = fl, osl = sl;
    tw = twistMove[tw * 18 + m];
    fl = flipMove[fl * 18 + m];
    sl = sliceMove[sl * 18 + m];
    path1.push(m);
    if (dfs1(depth - 1, face, maxTotal)) return true;
    path1.pop();
    tw = otw; fl = ofl; sl = osl;
  }
  return false;
}

function solveCube(cube, maxTotal, budget) {
  initialCube = cube;
  setState(cube);
  tw = twistOf();
  fl = flipOf();
  sl = sliceOf();
  path1.length = 0;
  path2.length = 0;
  nodes = 0;
  nodeBudget = budget;
  solution = null;
  const lb = phase1Bound();
  const top = Math.min(12, maxTotal);
  for (let d1 = lb; d1 <= top; d1++) {
    path1.length = 0;
    if (dfs1(d1, -1, maxTotal)) return solution;
  }
  return null;
}

function solve(cube) {
  for (let r = 0; r < LADDER.length; r++) {
    try {
      const sol = solveCube(cube, LADDER[r], NODE_BUDGETS[r]);
      if (sol) return sol;
    } catch (e) {
      if (e !== BUDGET_EXCEEDED) throw e;
      // Budget hit on this rung: retry with a larger allowance.
    }
  }
  return null;
}

// ---------- Driver ----------
function main() {
  // Input/output roots: the process driver passes the mounts as environment
  // variables (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR); the Docker driver
  // mounts real /input and /output, where those variables are unset. The
  // paths only locate the data; they never change what the program computes.
  const inputRoot = process.env.MAKEFUN_INPUT_DIR || process.argv[2] || "/input";
  const outputRoot = process.env.MAKEFUN_OUTPUT_DIR || process.argv[3] || "/output";
  buildMoveTables();
  buildPruneTables();
  const ids = readdirSync(inputRoot).filter((d) => /^i\d+$/.test(d)).sort();
  for (const id of ids) {
    let text = "";
    try {
      const s = readFileSync(join(inputRoot, id, "cube.txt"), "utf8").trim();
      const cube = fromFacelets(s);
      if (cube) {
        const sol = solve(cube);
        if (sol) text = sol.map((m) => MOVE_NAMES[m]).join(" ");
      }
    } catch (e) {
      text = "";
    }
    mkdirSync(join(outputRoot, id), { recursive: true });
    writeFileSync(join(outputRoot, id, "solution.txt"), text);
  }
}

main();
