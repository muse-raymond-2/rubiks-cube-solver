// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 6 December 2026".
// My own implementation of Kociemba's two-phase algorithm, written from the algorithm's
// published description. Cube format (facelet order, corner/edge numbering, the six face
// turns) follows the competition kit's published subject spec (generator/subject/cube.mjs).
//
// Program contract: reads /input/<id>/cube.txt (54-letter facelet string), writes
// /output/<id>/solution.txt (moves separated by whitespace). One run answers a set of
// 10 cubes. Deterministic: the search is budgeted by node count, never by the wall clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
const FACES = 'URFDLB';
const f = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const CORNER_FACELET: number[][] = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six face turns as cubie permutations and orientation changes (U R F D L B).
const BASIC_CP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const solvedCubie = (): Cubie => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});

// Compose: apply A then B. newCp[to] = A.cp[B.cp[to]], newCo[to] = (A.co[B.cp[to]] + B.co[to]) % 3.
function composeMove(a: { cp: number[]; co: number[]; ep: number[]; eo: number[] },
  b: { cp: number[]; co: number[]; ep: number[]; eo: number[] }) {
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = a.cp[from]; co[to] = (a.co[from] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = a.ep[from]; eo[to] = (a.eo[from] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 moves: move m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES: { cp: number[]; co: number[]; ep: number[]; eo: number[] }[] = [];
for (let face = 0; face < 6; face++) {
  const base = { cp: BASIC_CP[face], co: BASIC_CO[face], ep: BASIC_EP[face], eo: BASIC_EO[face] };
  MOVES.push(base);
  MOVES.push(composeMove(base, base));
  MOVES.push(composeMove(composeMove(base, base), base));
}
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// G1 moves (phase 2): U, D quarter/half/counter + R2, L2, F2, B2.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const OPPOSITE = [3, 4, 5, 0, 1, 2]; // face -> opposite face

function applyMove(c: Cubie, m: number): Cubie {
  const mv = MOVES[m];
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = mv.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + mv.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = mv.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + mv.eo[to]) % 2; }
  return { cp, co, ep, eo };
}

function toFacelets(c: Cubie): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

function fromFacelets(s: string): Cubie | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function binom(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
// twist: base-3 of co[0..6]; flip: bits of eo[0..10]; slice: combinadic of E-edge positions.
function twistIndex(co: number[]): number {
  let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t;
}
function twistCo(t: number): number[] {
  const co = new Array(8); let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3; return co;
}
function flipIndex(eo: number[]): number {
  let t = 0; for (let i = 10; i >= 0; i--) t = t * 2 + eo[i]; return t;
}
function flipEo(t: number): number[] {
  const eo = new Array(12); let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = t % 2; t = (t / 2) | 0; sum += eo[i]; }
  eo[11] = sum % 2; return eo;
}
function sliceIndex(ep: number[]): number {
  const p: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return binom(p[0], 1) + binom(p[1], 2) + binom(p[2], 3) + binom(p[3], 4);
}
function sliceEp(s: number): number[] {
  const p = new Array(4);
  let rest = s;
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (binom(n + 1, k) <= rest) n++;
    p[k - 1] = n; rest -= binom(n, k);
  }
  const ep = new Array(12); let sliceEdge = 8; let other = 0;
  for (let i = 0; i < 12; i++) {
    if (p.includes(i)) { ep[i] = sliceEdge++; } else { ep[i] = other++; }
  }
  return ep;
}
// permutation index (factorial number system) over values 0..n-1.
function permIndex(a: number[]): number {
  const n = a.length; let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx: number, n: number): number[] {
  const avail: number[] = []; for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const d = (idx / f) | 0; idx %= f; out[i] = avail.splice(d, 1)[0]; }
  return out;
}
const cpIndex = (cp: number[]): number => permIndex(cp);
function cpFromIndex(idx: number): number[] { return permFromIndex(idx, 8); }
const epUDIndex = (ep: number[]): number => permIndex(ep.slice(0, 8));
function epUDFromIndex(idx: number): number[] {
  const ep = permFromIndex(idx, 8); ep.push(8, 9, 10, 11); return ep;
}
const epEIndex = (ep: number[]): number => permIndex(ep.slice(8, 12).map((v) => v - 8));
function epEFromIndex(idx: number): number[] {
  const ep = [0, 1, 2, 3, 4, 5, 6, 7];
  const p = permFromIndex(idx, 4);
  for (let i = 0; i < 4; i++) ep.push(p[i] + 8);
  return ep;
}

// ---------------------------------------------------------------- move + pruning tables
// twist/flip/slice over all 18 moves; corner/edge perms over the 10 G1 moves (phase 2).
const TWIST_N = 2187, FLIP_N = 2048, SLICE_N = 495, CP_N = 40320, EPUD_N = 40320, EPE_N = 24;
const twistMove = new Uint16Array(TWIST_N * 18);
const flipMove = new Uint16Array(FLIP_N * 18);
const sliceMove = new Uint16Array(SLICE_N * 18);
const cpMove = new Uint16Array(CP_N * 18);
const epUDMove = new Uint16Array(EPUD_N * 10);
const epEMove = new Uint8Array(EPE_N * 10);

function buildMoveTables(): void {
  for (let t = 0; t < TWIST_N; t++) {
    const co = twistCo(t); const cp = [0, 1, 2, 3, 4, 5, 6, 7];
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m]; const nco = new Array(8);
      for (let to = 0; to < 8; to++) nco[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
      twistMove[t * 18 + m] = twistIndex(nco);
    }
  }
  for (let t = 0; t < FLIP_N; t++) {
    const eo = flipEo(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m]; const neo = new Array(12);
      for (let to = 0; to < 12; to++) neo[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
      flipMove[t * 18 + m] = flipIndex(neo);
    }
  }
  for (let s = 0; s < SLICE_N; s++) {
    const ep = sliceEp(s);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      sliceMove[s * 18 + m] = sliceIndex(nep);
    }
  }
  for (let c = 0; c < CP_N; c++) {
    const cp = cpFromIndex(c);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m]; const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[mv.cp[to]];
      cpMove[c * 18 + m] = cpIndex(ncp);
    }
  }
  for (let e = 0; e < EPUD_N; e++) {
    const ep = epUDFromIndex(e);
    for (let g = 0; g < 10; g++) {
      const mv = MOVES[G1_MOVES[g]]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      epUDMove[e * 10 + g] = epUDIndex(nep);
    }
  }
  for (let e = 0; e < EPE_N; e++) {
    const ep = epEFromIndex(e);
    for (let g = 0; g < 10; g++) {
      const mv = MOVES[G1_MOVES[g]]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      epEMove[e * 10 + g] = epEIndex(nep);
    }
  }
}

function bfsPrune(size: number, solved: number, moveTable: Uint16Array | Uint8Array,
  moves: number[], stride: number): Uint8Array {
  const dist = new Uint8Array(size).fill(255);
  dist[solved] = 0;
  const queue = new Int32Array(size); let head = 0, tail = 0;
  queue[tail++] = solved;
  while (head < tail) {
    const cur = queue[head++]; const d = dist[cur];
    for (let g = 0; g < moves.length; g++) {
      const nxt = moveTable[cur * stride + moves[g]];
      if (dist[nxt] === 255) { dist[nxt] = d + 1; queue[tail++] = nxt; }
    }
  }
  return dist;
}

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const G1_IDX = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]; // positions into the G1 move lists
let twistPrune: Uint8Array; let flipPrune: Uint8Array; let slicePrune: Uint8Array;
let cpPrune: Uint8Array; let epUDPrune: Uint8Array; let epEPrune: Uint8Array;
// Combined phase-2 pruning: (corner perm, E-slice perm) and (UD-edge perm, E-slice perm).
// Indexed [perm * 24 + slicePerm]; much tighter than the three separate tables.
let cpEPrune: Uint8Array; let euEPrune: Uint8Array;
function buildPruneTables(): void {
  twistPrune = bfsPrune(TWIST_N, 0, twistMove, ALL18, 18);
  flipPrune = bfsPrune(FLIP_N, 0, flipMove, ALL18, 18);
  slicePrune = bfsPrune(SLICE_N, 494, sliceMove, ALL18, 18);
  cpPrune = bfsPrune(CP_N, 0, cpMove, G1_MOVES, 18);
  epUDPrune = bfsPrune(EPUD_N, 0, epUDMove, G1_IDX, 10);
  epEPrune = bfsPrune(EPE_N, 0, epEMove, G1_IDX, 10);
  cpEPrune = bfsPairPrune(CP_N, cpMove, 18, G1_MOVES);
  euEPrune = bfsPairPrune(EPUD_N, epUDMove, 10, G1_IDX);
}
// BFS over pairs (a, b) where a moves by tableA (stride strideA, moves list) and b by epEMove.
function bfsPairPrune(sizeA: number, tableA: Uint16Array, strideA: number, movesA: number[]): Uint8Array {
  const N = sizeA * 24;
  const dist = new Uint8Array(N).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(N); let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++]; const d = dist[cur];
    const a = (cur / 24) | 0; const b = cur % 24;
    for (let g = 0; g < movesA.length; g++) {
      const na = tableA[a * strideA + movesA[g]];
      const nb = epEMove[b * 10 + g];
      const nxt = na * 24 + nb;
      if (dist[nxt] === 255) { dist[nxt] = d + 1; queue[tail++] = nxt; }
    }
  }
  return dist;
}

// ---------------------------------------------------------------- search
// Node budgets make the run deterministic (no wall clock anywhere).
const PER_CUBE_NODES = 25000000;
let nodeBudget = 0;
let nodeFloor = 0; // a search stops when nodeBudget reaches this (per-state caps)
function nodesLeft(): boolean { return nodeBudget > nodeFloor; }
function tick(): boolean { nodeBudget--; return nodeBudget > nodeFloor; }
// Phase-2 lower bound from the combined tables (tighter than the separate ones).
function h2bound(cp: number, eu: number, ee: number): number {
  const a = cpEPrune[cp * 24 + ee];
  const b = euEPrune[eu * 24 + ee];
  const m = a > b ? a : b;
  return m === 255 ? 99 : m;
}

// Phase 1, goal at every depth: enumerate solutions of any length up to maxDepth.
// Calls onSolution(seq) for each; stops early when it returns false or budget runs out.
function dfsPhase1Any(depth: number, maxDepth: number, prevFace: number,
  tw: number, fl: number, sl: number, seq: number[],
  onSolution: (seq: number[]) => boolean): boolean {
  if (!tick()) return false;
  if (tw === 0 && fl === 0 && sl === 494) return onSolution(seq);
  if (depth === maxDepth) return true;
  const rem = maxDepth - depth;
  const h = Math.max(twistPrune[tw], flipPrune[fl], slicePrune[sl]);
  if (h > rem) return true;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === OPPOSITE[prevFace] && face < prevFace) continue;
    seq.push(m);
    const ok = dfsPhase1Any(depth + 1, maxDepth, face,
      twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], seq, onSolution);
    seq.pop();
    if (!ok) return false;
  }
  return true;
}

// Phase 1: enumerate solutions of exactly maxDepth moves taking (tw,fl,sl) to solved.
// Calls onSolution(seq) for each; stops early when it returns false or budget runs out.
function dfsPhase1(depth: number, maxDepth: number, prevFace: number,
  tw: number, fl: number, sl: number, seq: number[],
  onSolution: (seq: number[]) => boolean): boolean {
  if (!tick()) return false;
  if (depth === maxDepth) {
    if (tw === 0 && fl === 0 && sl === 494) return onSolution(seq);
    return true;
  }
  const rem = maxDepth - depth;
  const h = Math.max(twistPrune[tw], flipPrune[fl], slicePrune[sl]);
  if (h > rem) return true;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === OPPOSITE[prevFace] && face < prevFace) continue;
    seq.push(m);
    const ok = dfsPhase1(depth + 1, maxDepth, face,
      twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], seq, onSolution);
    seq.pop();
    if (!ok) return false;
  }
  return true;
}

// Phase 2: IDA* over G1 moves; returns the shortest solution up to maxDepth, or null.
function dfsPhase2(depth: number, maxDepth: number, prevFace: number,
  cp: number, eu: number, ee: number, seq: number[]): number[] | null {
  if (!tick()) return null;
  if (depth === maxDepth) return (cp === 0 && eu === 0 && ee === 0) ? seq.slice() : null;
  const rem = maxDepth - depth;
  const h = h2bound(cp, eu, ee);
  if (h > rem) return null;
  for (let g = 0; g < 10; g++) {
    const m = G1_MOVES[g]; const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === OPPOSITE[prevFace] && face < prevFace) continue;
    seq.push(m);
    const res = dfsPhase2(depth + 1, maxDepth, face,
      cpMove[cp * 18 + m], epUDMove[eu * 10 + g], epEMove[ee * 10 + g], seq);
    seq.pop();
    if (res !== null) return res;
  }
  return null;
}
function solvePhase2(cp: number, eu: number, ee: number, maxDepth: number): number[] | null {
  const h = h2bound(cp, eu, ee);
  if (h > maxDepth) return null;
  for (let d = h; d <= maxDepth; d++) {
    if (!nodesLeft()) return null;
    const res = dfsPhase2(0, d, -1, cp, eu, ee, []);
    if (res !== null) return res;
    if (!nodesLeft()) return null;
  }
  return null;
}

// Collect up to `cap` phase-1 solutions of exactly `depth` moves (node-capped).
function collectPhase1(depth: number, tw: number, fl: number, sl: number, cap: number): number[][] {
  const out: number[][] = [];
  dfsPhase1(0, depth, -1, tw, fl, sl, [], (s1) => {
    out.push(s1.slice());
    return out.length < cap;
  });
  return out;
}

function solveCube(start: Cubie): number[] {
  const tw0 = twistIndex(start.co); const fl0 = flipIndex(start.eo); const sl0 = sliceIndex(start.ep);
  const cp0 = cpIndex(start.cp); const eu0 = epUDIndex(start.ep); const ee0 = epEIndex(start.ep);
  if (tw0 === 0 && fl0 === 0 && sl0 === 494 && cp0 === 0 && eu0 === 0 && ee0 === 0) return [];
  nodeBudget = PER_CUBE_NODES; nodeFloor = 0;
  let best = 99; let bestSeq: number[] | null = null;
  const h1 = Math.max(twistPrune[tw0], flipPrune[fl0], slicePrune[sl0]);
  // Safety net: a solution is only returned if replaying it really solves the cube.
  const isSolvedSeq = (seq: number[]): boolean => {
    let c = start;
    for (const m of seq) c = applyMove(c, m);
    return c.cp.every((v, i) => v === i) && c.co.every((v) => v === 0)
      && c.ep.every((v, i) => v === i) && c.eo.every((v) => v === 0);
  };
  const toState = (s1: number[]): { s1: number[]; cp: number; eu: number; ee: number; h2: number } => {
    let cur = start;
    for (const m of s1) cur = applyMove(cur, m);
    const cp = cpIndex(cur.cp); const eu = epUDIndex(cur.ep); const ee = epEIndex(cur.ep);
    return { s1: s1.slice(), cp, eu, ee, h2: h2bound(cp, eu, ee) };
  };
  const tryStates = (states: { s1: number[]; cp: number; eu: number; ee: number; h2: number }[],
    maxStates: number, perStateNodes: number): void => {
    const seen = new Set<string>();
    const uniq = states.filter((st) => {
      const k = st.cp + ',' + st.eu + ',' + st.ee;
      if (seen.has(k)) return false;
      seen.add(k); return true;
    });
    uniq.sort((a, b) => (a.s1.length + a.h2) - (b.s1.length + b.h2));
    for (const st of uniq.slice(0, maxStates)) {
      if (!nodesLeft()) break;
      if (st.s1.length + st.h2 >= best) continue;
      const maxD2 = Math.min(best - st.s1.length - 1, 16);
      if (st.h2 > maxD2) continue;
      nodeFloor = Math.max(0, nodeBudget - perStateNodes);
      const s2 = solvePhase2(st.cp, st.eu, st.ee, maxD2);
      nodeFloor = 0;
      if (s2 !== null) {
        const total = st.s1.length + s2.length;
        if (total < best) { best = total; bestSeq = st.s1.concat(s2); }
      }
    }
  };
  // Minimal phase-1 depth first: its states give the shortest totals.
  // Keep the first solution the search finds: re-enumerating the depth-d1min
  // tree from scratch may not reach another one inside the node cap.
  let d1min = -1; let firstMin: number[] | null = null;
  for (let d = h1; d <= 13; d++) {
    let found = false;
    dfsPhase1(0, d, -1, tw0, fl0, sl0, [], (s1) => { found = true; firstMin = s1.slice(); return false; });
    if (found) { d1min = d; break; }
    if (!nodesLeft()) break;
  }
  if (d1min > 0) {
    nodeFloor = Math.max(0, nodeBudget - 4000000);
    const sols = collectPhase1(d1min, tw0, fl0, sl0, 14);
    nodeFloor = 0;
    if (firstMin !== null) sols.unshift(firstMin);
    tryStates(sols.map(toState), 14, 5000000);
    // One depth deeper, if budget remains and the best is still mediocre.
    if (nodesLeft() && best > 21) {
      nodeFloor = Math.max(0, nodeBudget - 4000000);
      const sols2 = collectPhase1(d1min + 1, tw0, fl0, sl0, 80);
      nodeFloor = 0;
      tryStates(sols2.map(toState), 30, 4000000);
    }
  }
  if (bestSeq !== null && isSolvedSeq(bestSeq)) return bestSeq;
  // Fallback: any-length enumeration (depth 12) and deeper phase-2, generous budget.
  nodeBudget = 100000000; nodeFloor = 0;
  const states: { s1: number[]; cp: number; eu: number; ee: number; h2: number }[] = [];
  for (let m0 = 0; m0 < 18; m0++) {
    let perMove = 0;
    nodeFloor = Math.max(0, nodeBudget - 200000);
    const seq = [m0];
    dfsPhase1Any(1, 12, (m0 / 3) | 0,
      twistMove[tw0 * 18 + m0], flipMove[fl0 * 18 + m0], sliceMove[sl0 * 18 + m0],
      seq, (s1) => { states.push(toState(s1)); perMove++; return perMove < 15; });
    nodeFloor = 0;
    if (states.length > 0) break;
  }
  tryStates(states, 20, 5000000);
  if (bestSeq !== null && isSolvedSeq(bestSeq)) return bestSeq;
  for (let len1 = h1; len1 <= 13; len1++) {
    let found: number[] | null = null;
    dfsPhase1(0, len1, -1, tw0, fl0, sl0, [], (s1) => { found = s1.slice(); return false; });
    if (found !== null) {
      let cur = start;
      for (const m of found) cur = applyMove(cur, m);
      const s2 = solvePhase2(cpIndex(cur.cp), epUDIndex(cur.ep), epEIndex(cur.ep), 20);
      if (s2 !== null && isSolvedSeq(found.concat(s2))) return found.concat(s2);
    }
  }
  return []; // last resort: empty (scores 0 but stays a valid answer file)
}

// ---------------------------------------------------------------- main
function main(): void {
  buildMoveTables();
  buildPruneTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(text);
    let moves: number[] = [];
    if (cube !== null) moves = solveCube(cube);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}
main();
