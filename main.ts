// Rubik's Cube solver — Kociemba two-phase search with anytime improvement
// and a rotation-normalized 2x2 corner pattern database (PDB) bound.
//
// Written fresh for make.fun rubiks-cube-solver-01-run-20261206 (Mira,
// @ncan-ranger). Node 22, builtins only, single file. It reads the ten
// scrambled cubes from $MAKEFUN_INPUT_DIR/<id>/cube.txt (fallback /input)
// and writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt (fallback /output),
// one move string per cube in the half-turn metric.
//
// Method:
// - Phase 1 brings the cube into the subgroup H (corner/edge orientation
//   solved, slice edges home) over twist/flip/slice coordinates, pruned by
//   the standard paired pruning tables. Phase 2 finishes inside H over
//   corner-perm / edge-perm / slice-perm coordinates (IDA*).
// - Six frames: three axis orientations of the cube (the subgroup is
//   axis-dependent) times normal/inverse (NISS). Every frame has the same
//   optimal length but a very different search tree.
// - Anytime improvement: a first complete solution seeds an incumbent; the
//   solver then enumerates phase-1 prefixes depth by depth and keeps any
//   completion strictly shorter, pruning with bounds that tighten the
//   moment the incumbent improves.
// - Corner PDB bound: a rotation-normalized 2x2 corner pattern database
//   (7! x 3^6 = 3,674,160 states, max distance 11, built by BFS at
//   startup) bounds the remaining TOTAL solution length inside the
//   phase-1 enumeration. It captures the corner permutation+orientation
//   interaction that the separate corner-perm and twist tables miss, and
//   prunes phase-1 subtrees that cannot beat the incumbent. It is only
//   consulted when the remaining total length is below 11.
// - Deterministic by construction: every budget is a counted node budget,
//   never a clock, so two runs on the same input give byte-identical
//   output. A two-pass allocation gives every cube a starter budget, then
//   spends the remaining pool on the cubes not yet at their lower bound.
//
// All move/pruning tables are generated at startup; the repository ships
// code only (no lookup tables, no assets). Total budget 640,000,000 nodes.

import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

export type Cube = {
  cp: Uint8Array; // corner permutation, positions URF UFL ULB UBR DFR DLF DBL DRB
  co: Uint8Array; // corner orientation (0..2)
  ep: Uint8Array; // edge permutation, positions UR UF UL UB DR DF DL DB FR FL BL BR
  eo: Uint8Array; // edge orientation (0..1)
};
export type Budget = { left: number };
type BoundHolder = { len: number };
type SolutionHolder = { moves: number[] | null; len: number };
type Frame = { cube: Cube; map: (moves: readonly number[]) => number[]; lb1: number };
type CubeState = {
  cube: Cube; frames: Frame[]; holder: SolutionHolder;
  totalLB: number; lb1min: number; started: boolean;
  // Per frame/depth: 0 = not attempted, 1 = interrupted, 2 = fully enumerated.
  coverage: Uint8Array[];
};
type Vec3 = [number, number, number];
type Sticker3D = [number, number, number, number, number, number];
type RotationFn = (x: number, y: number, z: number) => Vec3;
type Rotation = { apply: RotationFn; pi: Uint8Array; sigma: Uint8Array; sigmaInv: Uint8Array };

const FACES = 'URFDLB';
const SUFFIX = ['', '2', "'"];
const PASS1_NODES = 12_000_000;
const TOTAL_NODES = 640_000_000;
const MAX_D1 = 15;

// Coordinate sizes.
const NTW = 2187; // corner twist (3^7)
const NFL = 2048; // edge flip (2^11)
const NSL = 495; // slice-edge combination C(12,4)
const NPERM8 = 40320; // 8!
const NSP = 24; // slice permutation 4!
const SLICE_SOLVED = 494; // solved slice coordinate (combination unranking order)
// Corner PDB sizes: 7 tracked corners, 7! perms x 3^6 twists.
const CPDB_PERMS = 5040;
const CPDB_TWISTS = 729;
const CPDB_SIZE = CPDB_PERMS * CPDB_TWISTS; // 3,674,160

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U D turns + R2 F2 L2 B2

// The six basic quarter turns as cubie permutations (the shared cube
// definition the checker replays with). Faces U R F D L B = 0..5.
const BCp = [[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const BCo = [[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const BEp = [[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const BEo = [[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];

// Kociemba facelet layout: faces U R F D L B, nine facelets each.
const CF = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// Corner positions in 3D (x: R+, y: U+, z: F+).
const POS3D: Vec3[] = [[1,1,1],[-1,1,1],[-1,1,-1],[1,1,-1],[1,-1,1],[-1,-1,1],[-1,-1,-1],[1,-1,-1]];
// The seven corners tracked by the PDB (all but the DBL reference corner).
const TRACKED = [0, 1, 2, 3, 4, 5, 7];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

export const MC: Cube[] = new Array(18); // the 18 moves as cubes; index face*3 + (power-1)

let twM!: Uint16Array; let flM!: Uint16Array; let slM!: Uint16Array;
let cpM!: Uint16Array; let epM!: Uint16Array; let spM!: Uint16Array;
let pTS!: Uint8Array; let pFS!: Uint8Array; let pTF!: Uint8Array;
let pCP!: Uint8Array; let pCH!: Uint8Array; let pCSP!: Uint8Array; let pESP!: Uint8Array;
// Corner PDB + normalization maps (built by buildCornerPDB).
let cornerDist!: Uint8Array;
let refPos!: Uint8Array; // refPos[cpRank] = position of the DBL cubie
let oriAt!: Uint8Array; // oriAt[twist*8 + pos] = corner orientation at pos
let permBase!: Int32Array; // permBase[cpRank*3 + refOri] = normalized perm rank * 729
let normTwist!: Uint16Array; // normTwist[(pos*3 + refOri)*2187 + twist] = normalized twist code
let ROTATIONS: Rotation[] = [];

export function newCube(): Cube {
  return {
    cp: new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7]),
    co: new Uint8Array(8),
    ep: new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    eo: new Uint8Array(12),
  };
}
function cloneCube(c: Cube): Cube {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// dst = a * b in the kit's multiply convention.
function mulC(a: Cube, b: Cube, dst: Cube): Cube {
  for (let i = 0; i < 8; i++) {
    const p = b.cp[i];
    dst.cp[i] = a.cp[p];
    dst.co[i] = (a.co[p] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const p = b.ep[i];
    dst.ep[i] = a.ep[p];
    dst.eo[i] = (a.eo[p] + b.eo[i]) % 2;
  }
  return dst;
}
function inverseCube(c: Cube): Cube {
  const out = newCube();
  for (let i = 0; i < 8; i++) { const p = c.cp[i]; out.cp[p] = i; out.co[p] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const p = c.ep[i]; out.ep[p] = i; out.eo[p] = c.eo[i]; }
  return out;
}
export function applyMoves(cube: Cube, moves: readonly number[]): Cube {
  let a = cloneCube(cube);
  let b = newCube();
  for (let i = 0; i < moves.length; i++) {
    mulC(a, MC[moves[i]], b);
    const t = a; a = b; b = t;
  }
  return a;
}
export function isSolved(c: Cube): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function moveName(m: number): string {
  return FACES[(m / 3) | 0] + SUFFIX[m % 3];
}

// ---------------------------------------------------------------- facelets
function permParity(a: Uint8Array): number {
  let p = 0;
  for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) if (a[i] > a[j]) p ^= 1;
  return p;
}
export function fromFacelets(text: string): Cube {
  if (text.length !== 54 || !/^[URFDLB]{54}$/.test(text)) throw new Error('cube.txt: not 54 URFDLB facelets');
  const counts = new Uint8Array(6);
  for (let i = 0; i < 54; i++) counts[FACES.indexOf(text[i])]++;
  for (let f = 0; f < 6; f++) {
    if (text[f * 9 + 4] !== FACES[f] || counts[f] !== 9) throw new Error('cube.txt: bad centers or color counts');
  }
  const c = newCube();
  let seenC = 0, seenE = 0, twistSum = 0, flipSum = 0;
  for (let p = 0; p < 8; p++) {
    let ori = -1;
    for (let o = 0; o < 3; o++) {
      const col = text[CF[p][o]];
      if (col === 'U' || col === 'D') { ori = o; break; }
    }
    if (ori < 0) throw new Error('cube.txt: bad corner');
    const col1 = text[CF[p][(ori + 1) % 3]];
    const col2 = text[CF[p][(ori + 2) % 3]];
    let cubie = -1;
    for (let j = 0; j < 8; j++) {
      if (CCOL[j][1] === col1 && CCOL[j][2] === col2) { cubie = j; break; }
    }
    if (cubie < 0 || text[CF[p][ori]] !== CCOL[cubie][0] || (seenC & (1 << cubie)) !== 0) {
      throw new Error('cube.txt: bad or repeated corner');
    }
    seenC |= 1 << cubie;
    c.cp[p] = cubie; c.co[p] = ori; twistSum += ori;
  }
  for (let p = 0; p < 12; p++) {
    const a = text[EF[p][0]], b = text[EF[p][1]];
    let cubie = -1, ori = 0;
    for (let j = 0; j < 12; j++) {
      if (ECOL[j][0] === a && ECOL[j][1] === b) { cubie = j; ori = 0; break; }
      if (ECOL[j][0] === b && ECOL[j][1] === a) { cubie = j; ori = 1; break; }
    }
    if (cubie < 0 || (seenE & (1 << cubie)) !== 0) throw new Error('cube.txt: bad or repeated edge');
    seenE |= 1 << cubie;
    c.ep[p] = cubie; c.eo[p] = ori; flipSum += ori;
  }
  if (seenC !== 255 || seenE !== 4095 || twistSum % 3 !== 0 || flipSum % 2 !== 0
      || permParity(c.cp) !== permParity(c.ep)) {
    throw new Error('cube.txt: unsolvable cube');
  }
  return c;
}
function toFacelets(c: Cube): string {
  const out = new Array<string>(54);
  for (let f = 0; f < 6; f++) for (let i = 0; i < 9; i++) out[f * 9 + i] = FACES[f];
  for (let p = 0; p < 8; p++) {
    for (let s = 0; s < 3; s++) out[CF[p][(s + c.co[p]) % 3]] = CCOL[c.cp[p]][s];
  }
  for (let p = 0; p < 12; p++) {
    for (let s = 0; s < 2; s++) out[EF[p][(s + c.eo[p]) % 2]] = ECOL[c.ep[p]][s];
  }
  return out.join('');
}

// -------------------------------------------------------------- coordinates
// Binomial coefficients C(n,k) for n<=12, k<=4, flat [n*5+k].
const CHOOSE = new Uint16Array(13 * 5);
const PERM_POOL = new Uint8Array(12); // scratch for unranking (single-threaded use)

function rankPerm(a: Uint8Array, start: number, n: number): number {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    const v = a[start + i];
    for (let j = i + 1; j < n; j++) if (a[start + j] < v) smaller++;
    r = r * (n - i) + smaller;
  }
  return r;
}
function unrankPerm(a: Uint8Array, start: number, n: number, rank: number, off: number): void {
  for (let i = 0; i < n; i++) PERM_POOL[i] = i + off;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - i - 1];
    const d = (rank / f) | 0;
    rank -= d * f;
    a[start + i] = PERM_POOL[d];
    for (let j = d; j < n - i - 1; j++) PERM_POOL[j] = PERM_POOL[j + 1];
  }
}

export function getTwist(c: Cube): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + c.co[i];
  return v;
}
function setTwist(c: Cube, v: number): void {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { const d = v % 3; v = (v / 3) | 0; c.co[i] = d; sum += d; }
  c.co[7] = (3 - (sum % 3)) % 3;
}
function getFlip(c: Cube): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + c.eo[i];
  return v;
}
function setFlip(c: Cube, v: number): void {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { const d = v & 1; v >>= 1; c.eo[i] = d; sum += d; }
  c.eo[11] = sum & 1;
}
function getSlice(c: Cube): number {
  let r = 0, k = 1;
  for (let p = 0; p < 12; p++) {
    if (c.ep[p] >= 8) { r += CHOOSE[p * 5 + k]; k++; }
  }
  return r;
}
function setSlice(c: Cube, rank: number): void {
  let k = 4, ordinary = 7;
  for (let p = 11; p >= 0; p--) {
    const comb = CHOOSE[p * 5 + k];
    if (k > 0 && rank >= comb) { c.ep[p] = 7 + k; rank -= comb; k--; }
    else c.ep[p] = ordinary--;
  }
}
export function getCPerm(c: Cube): number { return rankPerm(c.cp, 0, 8); }
function setCPerm(c: Cube, r: number): void { unrankPerm(c.cp, 0, 8, r, 0); }
function getEPerm8(c: Cube): number { return rankPerm(c.ep, 0, 8); }
function setEPerm8(c: Cube, r: number): void {
  unrankPerm(c.ep, 0, 8, r, 0);
  for (let i = 8; i < 12; i++) c.ep[i] = i;
}
function getSPerm(c: Cube): number { return rankPerm(c.ep, 8, 4); }
function setSPerm(c: Cube, r: number): void {
  for (let i = 0; i < 8; i++) c.ep[i] = i;
  unrankPerm(c.ep, 8, 4, r, 8);
}

// ------------------------------------------------------------------- tables
function makeMoveTable(size: number, moves: number[], setter: (c: Cube, v: number) => void, getter: (c: Cube) => number): Uint16Array {
  const t = new Uint16Array(size * 18);
  const a = newCube(), b = newCube();
  for (let v = 0; v < size; v++) {
    setter(a, v);
    const off = v * 18;
    for (let j = 0; j < moves.length; j++) {
      const m = moves[j];
      mulC(a, MC[m], b);
      t[off + m] = getter(b);
    }
  }
  return t;
}
function bfsSingle(size: number, moveT: Uint16Array, moves: number[]): Uint8Array {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s] + 1, off = s * 18;
    for (let i = 0; i < moves.length; i++) {
      const ns = moveT[off + moves[i]];
      if (dist[ns] === 255) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  if (qt !== size) throw new Error('incomplete single pruning table');
  return dist;
}
function bfsPair(sizeA: number, sizeB: number, moveA: Uint16Array, moveB: Uint16Array, moves: number[], startA: number, startB: number): Uint8Array {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  const s0 = startA * sizeB + startB;
  dist[s0] = 0; q[qt++] = s0;
  while (qh < qt) {
    const s = q[qh++];
    const a = (s / sizeB) | 0, b = s - a * sizeB;
    const d = dist[s] + 1, aOff = a * 18, bOff = b * 18;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const ns = moveA[aOff + m] * sizeB + moveB[bOff + m];
      if (dist[ns] === 255) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  if (qt !== size) throw new Error('incomplete paired pruning table');
  return dist;
}

export function initTables(): void {
  for (let n = 0; n <= 12; n++) {
    CHOOSE[n * 5] = 1;
    for (let k = 1; k <= 4; k++) {
      if (k <= n) CHOOSE[n * 5 + k] = CHOOSE[(n - 1) * 5 + k - 1] + CHOOSE[(n - 1) * 5 + k];
    }
  }
  // The 18 moves as cubes: powers of each basic quarter turn.
  for (let f = 0; f < 6; f++) {
    const basic = newCube();
    basic.cp.set(BCp[f]); basic.co.set(BCo[f]);
    basic.ep.set(BEp[f]); basic.eo.set(BEo[f]);
    let power = newCube();
    for (let p = 0; p < 3; p++) {
      const next = newCube();
      mulC(power, basic, next);
      MC[f * 3 + p] = next;
      power = next;
    }
  }
  twM = makeMoveTable(NTW, ALL18, setTwist, getTwist);
  flM = makeMoveTable(NFL, ALL18, setFlip, getFlip);
  slM = makeMoveTable(NSL, ALL18, setSlice, getSlice);
  cpM = makeMoveTable(NPERM8, ALL18, setCPerm, getCPerm);
  epM = makeMoveTable(NPERM8, P2MOVES, setEPerm8, getEPerm8);
  spM = makeMoveTable(NSP, P2MOVES, setSPerm, getSPerm);
  pTS = bfsPair(NTW, NSL, twM, slM, ALL18, 0, SLICE_SOLVED);
  pFS = bfsPair(NFL, NSL, flM, slM, ALL18, 0, SLICE_SOLVED);
  pTF = bfsPair(NTW, NFL, twM, flM, ALL18, 0, 0);
  pCP = bfsSingle(NPERM8, cpM, ALL18);
  pCH = bfsSingle(NPERM8, cpM, P2MOVES);
  pCSP = bfsPair(NPERM8, NSP, cpM, spM, P2MOVES, 0, 0);
  pESP = bfsPair(NPERM8, NSP, epM, spM, P2MOVES, 0, 0);
}

// ------------------------------------------------- whole-cube reorientation
function facelet3D(idx: number): Sticker3D {
  const face = (idx / 9) | 0, r = ((idx % 9) / 3) | 0, c = idx % 3;
  switch (face) {
    case 0: return [c - 1, 1, r - 1, 0, 1, 0];
    case 1: return [1, 1 - r, 1 - c, 1, 0, 0];
    case 2: return [c - 1, 1 - r, 1, 0, 0, 1];
    case 3: return [c - 1, -1, 1 - r, 0, -1, 0];
    case 4: return [-1, 1 - r, c - 1, -1, 0, 0];
    default: return [1 - c, 1 - r, -1, 0, 0, -1];
  }
}
const stickerLookup = (() => {
  const m = new Map<string, number>();
  for (let i = 0; i < 54; i++) m.set(facelet3D(i).join(','), i);
  return m;
})();
function makeRotation(R: RotationFn): Rotation {
  const pi = new Uint8Array(54);
  const sigma = new Uint8Array(6), sigmaInv = new Uint8Array(6);
  for (let i = 0; i < 54; i++) {
    const d = facelet3D(i);
    const p = R(d[0], d[1], d[2]), n = R(d[3], d[4], d[5]);
    const dest = stickerLookup.get([p[0], p[1], p[2], n[0], n[1], n[2]].join(','));
    if (dest === undefined) throw new Error('invalid spatial rotation');
    pi[i] = dest;
  }
  for (let f = 0; f < 6; f++) { sigma[f] = (pi[f * 9 + 4] / 9) | 0; sigmaInv[sigma[f]] = f; }
  return { apply: R, pi, sigma, sigmaInv };
}
function rotCube(c: Cube, rot: Rotation): Cube {
  const s = toFacelets(c);
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[rot.pi[i]] = FACES[rot.sigma[FACES.indexOf(s[i])]];
  return fromFacelets(out.join(''));
}

// ------------------------------------------- corner PDB (2x2, rotation-normalized)
// The reference corner is the DBL cubie (cubie 6, position 6). A PDB state
// is the configuration of the other seven corners, normalized by the unique
// whole-cube rotation that puts cubie 6 back at position 6 with orientation
// 0. State space 7! x 3^6 = 3,674,160; distances in face turns, max 11.
// Admissibility: every 3x3 face turn maps, under rotation normalization, to
// exactly one nontrivial U/R/F turn of the normalized 2x2 corner state, so
// any L-move 3x3 solution induces an L-move 2x2 solution of the normalized
// corners. Hence the PDB distance lower-bounds the remaining TOTAL solution
// length. It is only ever compared against remaining total length, never
// against remaining phase-1 depth.

function allProperRotations(): Rotation[] {
  const rots: Rotation[] = [];
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) {
    if (a === b) continue;
    const c = 3 - a - b;
    const axes = [a, b, c];
    let inv = 0;
    for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (axes[i] > axes[j]) inv++;
    const permSign = (inv & 1) === 0 ? 1 : -1;
    for (let sx = -1; sx <= 1; sx += 2) for (let sy = -1; sy <= 1; sy += 2) for (let sz = -1; sz <= 1; sz += 2) {
      if (permSign * sx * sy * sz !== 1) continue;
      const s = [sx, sy, sz];
      const R: RotationFn = (x, y, z) => {
        const v = [x, y, z];
        return [s[0] * v[a], s[1] * v[b], s[2] * v[c]];
      };
      rots.push(makeRotation(R));
    }
  }
  if (rots.length !== 24) throw new Error('expected 24 proper rotations');
  return rots;
}

// Factorial rank of the seven tracked cubies over TRACKED positions.
// Cubie values are 0..5 and 7; pairwise comparisons are all the rank needs,
// so no remapping of 7 -> 6 is required.
function trackedPermRank(cp: Uint8Array): number {
  let r = 0;
  for (let i = 0; i < 7; i++) {
    const v = cp[TRACKED[i]];
    let smaller = 0;
    for (let j = i + 1; j < 7; j++) if (cp[TRACKED[j]] < v) smaller++;
    r = r * (7 - i) + smaller;
  }
  return r;
}
// Base-3 code of the corner orientations at positions 0..5 (co[7] follows
// from the orientation sum being 0 mod 3, with co[6] == 0).
function twist6Code(co: Uint8Array): number {
  let code = 0;
  for (let p = 0; p < 6; p++) code = code * 3 + co[p];
  return code;
}
function setTwist6(c: Cube, code: number): void {
  let sum = 0;
  for (let p = 5; p >= 0; p--) { const o = code % 3; code = (code / 3) | 0; c.co[p] = o; sum += o; }
  c.co[6] = 0;
  c.co[7] = (3 - (sum % 3)) % 3;
}

export function buildCornerPDB(): void {
  const rotations = allProperRotations();
  // Each rotation's effect on corners: rotPos[ri*8+p] = where the cubie at
  // position p goes; rotDelta[ri*8+p] = orientation added to it (mod 3).
  // The delta is derived from facelets: sticker 0 of the corner at p sits
  // at facelet CF[p][0]; after rotation it sits at pi[CF[p][0]], which is
  // CF[q][delta]. A rotation preserves the cyclic sticker order, so the
  // same delta works for every starting orientation (checked below).
  const rotPos = new Uint8Array(24 * 8);
  const rotDelta = new Uint8Array(24 * 8);
  for (let ri = 0; ri < 24; ri++) {
    const rot = rotations[ri];
    for (let p = 0; p < 8; p++) {
      const t = rot.apply(POS3D[p][0], POS3D[p][1], POS3D[p][2]);
      let q = -1;
      for (let cand = 0; cand < 8; cand++) {
        if (POS3D[cand][0] === t[0] && POS3D[cand][1] === t[1] && POS3D[cand][2] === t[2]) { q = cand; break; }
      }
      if (q < 0) throw new Error('corner rotation position not found');
      const delta = CF[q].indexOf(rot.pi[CF[p][0]]);
      if (delta < 0) throw new Error('corner rotation orientation not found');
      rotPos[ri * 8 + p] = q;
      rotDelta[ri * 8 + p] = delta;
      for (let o = 1; o < 3; o++) {
        if (CF[q].indexOf(rot.pi[CF[p][o]]) !== (o + delta) % 3) {
          throw new Error('inconsistent cyclic corner rotation');
        }
      }
    }
  }
  // normRot[p*3+o]: the unique rotation sending the DBL cubie at position p
  // with orientation o back to position 6 with orientation 0.
  const normRot = new Uint8Array(24);
  for (let p = 0; p < 8; p++) for (let o = 0; o < 3; o++) {
    let found = -1;
    const need = (3 - o) % 3;
    for (let ri = 0; ri < 24; ri++) {
      if (rotPos[ri * 8 + p] === 6 && rotDelta[ri * 8 + p] === need) {
        if (found !== -1) throw new Error('non-unique corner normalization');
        found = ri;
      }
    }
    if (found < 0) throw new Error('missing corner normalization');
    normRot[p * 3 + o] = found;
  }
  // Index-space move tables for the nine U/R/F turns (moves 0..8), built by
  // simulating each move on decoded states with the MC cubes.
  const permMove: Uint16Array[] = [];
  const twistMove: Uint16Array[] = [];
  const a = newCube(), b = newCube();
  const compact = new Uint8Array(7);
  for (let m = 0; m < 9; m++) {
    const pm = new Uint16Array(CPDB_PERMS);
    const tm = new Uint16Array(CPDB_TWISTS);
    permMove.push(pm); twistMove.push(tm);
    a.co.fill(0); a.cp[6] = 6;
    for (let rank = 0; rank < CPDB_PERMS; rank++) {
      unrankPerm(compact, 0, 7, rank, 0);
      for (let i = 0; i < 7; i++) {
        const v = compact[i];
        a.cp[TRACKED[i]] = v === 6 ? 7 : v;
      }
      mulC(a, MC[m], b);
      pm[rank] = trackedPermRank(b.cp);
    }
    for (let p = 0; p < 8; p++) a.cp[p] = p;
    for (let code = 0; code < CPDB_TWISTS; code++) {
      setTwist6(a, code);
      mulC(a, MC[m], b);
      tm[code] = twist6Code(b.co);
    }
  }
  // BFS over the normalized 2x2 corner space from the solved state.
  cornerDist = new Uint8Array(CPDB_SIZE).fill(255);
  const queue = new Int32Array(CPDB_SIZE);
  let qh = 0, qt = 0, maxD = 0;
  cornerDist[0] = 0; queue[qt++] = 0;
  while (qh < qt) {
    const s = queue[qh++];
    const perm = (s / CPDB_TWISTS) | 0;
    const tw = s - perm * CPDB_TWISTS;
    const nd = cornerDist[s] + 1;
    for (let m = 0; m < 9; m++) {
      const ns = permMove[m][perm] * CPDB_TWISTS + twistMove[m][tw];
      if (cornerDist[ns] === 255) {
        cornerDist[ns] = nd;
        queue[qt++] = ns;
        if (nd > maxD) maxD = nd;
      }
    }
  }
  if (qt !== CPDB_SIZE || maxD !== 11) throw new Error('invalid corner pattern database');
  // Normalization lookup maps.
  refPos = new Uint8Array(NPERM8);
  oriAt = new Uint8Array(NTW * 8);
  permBase = new Int32Array(NPERM8 * 3);
  normTwist = new Uint16Array(24 * NTW);
  const dec = newCube();
  const rotCP = new Uint8Array(8);
  const rotCO = new Uint8Array(8);
  for (let rank = 0; rank < NPERM8; rank++) {
    setCPerm(dec, rank);
    for (let p = 0; p < 8; p++) if (dec.cp[p] === 6) { refPos[rank] = p; break; }
  }
  for (let tw = 0; tw < NTW; tw++) {
    setTwist(dec, tw);
    oriAt.set(dec.co, tw * 8);
  }
  for (let rank = 0; rank < NPERM8; rank++) {
    setCPerm(dec, rank);
    const p = refPos[rank];
    for (let o = 0; o < 3; o++) {
      const off = normRot[p * 3 + o] * 8;
      for (let src = 0; src < 8; src++) rotCP[rotPos[off + src]] = dec.cp[src];
      permBase[rank * 3 + o] = trackedPermRank(rotCP) * CPDB_TWISTS;
    }
  }
  for (let key = 0; key < 24; key++) {
    const off = normRot[key] * 8;
    const dst = key * NTW;
    for (let tw = 0; tw < NTW; tw++) {
      setTwist(dec, tw);
      for (let src = 0; src < 8; src++) {
        const q = rotPos[off + src];
        rotCO[q] = (dec.co[src] + rotDelta[off + src]) % 3;
      }
      normTwist[dst + tw] = twist6Code(rotCO);
    }
  }
}

// PDB distance of a corner state given its corner-perm rank and twist rank.
export function cornerPDBDistance(cpRank: number, twRank: number): number {
  const p = refPos[cpRank];
  const o = oriAt[twRank * 8 + p];
  return cornerDist[permBase[cpRank * 3 + o] + normTwist[(p * 3 + o) * NTW + twRank]];
}
export function cornerDistTable(): Uint8Array { return cornerDist; }

// ------------------------------------------------------------------- search
function phase1LB(cube: Cube): number {
  const tw = getTwist(cube), fl = getFlip(cube), sl = getSlice(cube);
  return Math.max(pTS[tw * NSL + sl], pFS[fl * NSL + sl], pTF[tw * NFL + fl]);
}
function phase2LB(endCube: Cube): { cp: number; ep: number; sp: number; lb: number } {
  const cp = getCPerm(endCube), ep = getEPerm8(endCube), sp = getSPerm(endCube);
  return { cp, ep, sp, lb: Math.max(pCSP[cp * NSP + sp], pESP[ep * NSP + sp]) };
}

// Enumerate every canonical move sequence of exactly depth D landing in the
// subgroup H (twist 0, flip 0, slice 494). Nodes whose corner-perm distance
// exceeds the bound are pruned (a valid bound on any completion); the bound
// is boundHolder.len - 1, read fresh at every node, so an improvement found
// mid-enumeration tightens the rest of the search at once. Children on a
// phase-1-shortest path (heuristic == remaining - 1) are tried first.
// cb(path, cornerPermCoord) returning true stops early; the caller rebuilds
// the endpoint cube with applyMoves only for endpoints worth a closer look.
// Returns true when the enumeration ran to completion (budget not blown).
function enumPhase1(cube: Cube, D: number, budget: Budget, boundHolder: BoundHolder, cb: (path: number[], cp: number) => boolean): boolean {
  const path = new Array<number>(D);
  const childM = new Int8Array(D * 18);
  const childShort = new Int8Array(D * 18);
  const childTw = new Int16Array(D * 18);
  const childFl = new Int16Array(D * 18);
  const childSl = new Int16Array(D * 18);
  const childCp = new Int32Array(D * 18);
  let blown = false;
  function dfs(depth: number, tw: number, fl: number, sl: number, cp: number, prevFace: number): boolean {
    if (depth === D) {
      if (tw === 0 && fl === 0 && sl === SLICE_SOLVED) {
        if (cb(path.slice(), cp)) return true;
        if (budget.left <= 0) { blown = true; return true; }
      }
      return false;
    }
    const rem = D - depth, nextRem = rem - 1, nextDepth = depth + 1;
    const twOff = tw * 18, flOff = fl * 18, slOff = sl * 18, cpOff = cp * 18;
    const slot0 = depth * 18;
    let n = 0;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === prevFace) continue;
      if (prevFace >= 0 && f % 3 === prevFace % 3 && f < prevFace) continue;
      if (budget.left <= 0) { blown = true; return true; }
      budget.left--;
      const ntw = twM[twOff + m], nfl = flM[flOff + m], nsl = slM[slOff + m];
      const h = Math.max(pTS[ntw * NSL + nsl], pFS[nfl * NSL + nsl], pTF[ntw * NFL + nfl]);
      if (h > nextRem) continue;
      const ncp = cpM[cpOff + m];
      const bound = boundHolder.len - 1;
      if (nextDepth + pCP[ncp] > bound) continue;
      // Corner PDB bound: remaining TOTAL length, never phase-1 depth.
      const remaining = bound - nextDepth;
      if (remaining < 11 && cornerPDBDistance(ncp, ntw) > remaining) continue;
      const slot = slot0 + n++;
      childM[slot] = m;
      childShort[slot] = h === nextRem ? 0 : 1;
      childTw[slot] = ntw; childFl[slot] = nfl; childSl[slot] = nsl; childCp[slot] = ncp;
    }
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < n; i++) {
        const slot = slot0 + i;
        if (childShort[slot] !== pass) continue;
        const m = childM[slot];
        path[depth] = m;
        if (dfs(nextDepth, childTw[slot], childFl[slot], childSl[slot], childCp[slot], (m / 3) | 0)) return true;
      }
    }
    return false;
  }
  dfs(0, getTwist(cube), getFlip(cube), getSlice(cube), getCPerm(cube), -1);
  return !blown;
}

// Phase 2: depth-bounded DFS inside H; returns a solution of length <= depth
// (the first found in canonical move order), or null.
function phase2DFS(cp: number, ep: number, sp: number, depth: number, budget: Budget): number[] | null {
  if (depth < 0) return null;
  if (Math.max(pCSP[cp * NSP + sp], pESP[ep * NSP + sp]) > depth) return null;
  if (cp === 0 && ep === 0 && sp === 0) return [];
  const path = new Int8Array(depth);
  let foundLen = -1, blown = false;
  function dfs(c: number, e: number, s: number, rem: number, prevFace: number, ply: number): boolean {
    if (c === 0 && e === 0 && s === 0) { foundLen = ply; return true; }
    if (rem === 0) return false;
    const cOff = c * 18, eOff = e * 18, sOff = s * 18;
    const nextRem = rem - 1;
    for (let i = 0; i < P2MOVES.length; i++) {
      const m = P2MOVES[i], f = (m / 3) | 0;
      if (f === prevFace) continue;
      if (prevFace >= 0 && f % 3 === prevFace % 3 && f < prevFace) continue;
      if (budget.left <= 0) { blown = true; return false; }
      budget.left--;
      const nc = cpM[cOff + m], ns = spM[sOff + m];
      if (pCSP[nc * NSP + ns] > nextRem) continue;
      const ne = epM[eOff + m];
      if (pESP[ne * NSP + ns] > nextRem) continue;
      path[ply] = m;
      if (dfs(nc, ne, ns, nextRem, f, ply + 1)) return true;
      if (blown) return false;
    }
    return false;
  }
  if (!dfs(cp, ep, sp, depth, -1, 0)) return null;
  const out = new Array<number>(foundLen);
  for (let i = 0; i < foundLen; i++) out[i] = path[i];
  return out;
}
// Shortest phase-2 completion of an H cube, up to cap moves (IDA* deepening).
function phase2Min(endCube: Cube, cap: number, budget: Budget): number[] | null {
  const { cp, ep, sp, lb } = phase2LB(endCube);
  for (let d = lb; d <= cap; d++) {
    const r = phase2DFS(cp, ep, sp, d, budget);
    if (r !== null) return r;
    if (budget.left <= 0) return null;
  }
  return null;
}
// Reduce adjacent turns and turns separated only by their commuting
// opposite face. Within each consecutive axis block, emit the lower
// numbered face first. Every transformation preserves the cube action, so
// this can only shorten (never lengthen) a candidate solution.
function normalizeMoves(moves: readonly number[]): number[] {
  type Block = { axis: number; low: number; high: number };
  const blocks: Block[] = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    const axis = face % 3;
    const power = (m % 3) + 1;
    let block = blocks[blocks.length - 1];
    if (block === undefined || block.axis !== axis) {
      block = { axis, low: 0, high: 0 };
      blocks.push(block);
    }
    if (face < 3) block.low = (block.low + power) % 4;
    else block.high = (block.high + power) % 4;
    if (block.low === 0 && block.high === 0) blocks.pop();
  }
  const out: number[] = [];
  for (const block of blocks) {
    if (block.low !== 0) out.push(block.axis * 3 + block.low - 1);
    if (block.high !== 0) out.push((block.axis + 3) * 3 + block.high - 1);
  }
  return out;
}
// Accept a candidate only after normalizing it and verifying it solves the
// original cube, so an incorrect frame mapping cannot poison the incumbent.
function keepSolution(st: CubeState, candidate: readonly number[]): boolean {
  const moves = normalizeMoves(candidate);
  if (moves.length >= st.holder.len) return false;
  if (!isSolved(applyMoves(st.cube, moves))) return false;
  st.holder.moves = moves;
  st.holder.len = moves.length;
  return true;
}
// A first complete solution: phase 1 at increasing depth, phase 2 optimal
// for the first endpoint that completes within totalCap moves total.
// Normal starter uses totalCap=25; a missing-incumbent retry may use 30.
function firstSolution(cube: Cube, budget: Budget, totalCap = 25): number[] | null {
  for (let d1 = phase1LB(cube); d1 <= Math.min(14, totalCap); d1++) {
    let answer: number[] | null = null;
    const completed = enumPhase1(cube, d1, budget, { len: totalCap + 1 }, (path) => {
      const endpoint = applyMoves(cube, path);
      // Every H state has a phase-2 solution within 18 moves.
      const cap2 = Math.min(18, totalCap - d1);
      const second = phase2Min(endpoint, cap2, budget);
      if (second !== null) { answer = path.concat(second); return true; }
      return false;
    });
    if (answer !== null) return answer;
    if (!completed || budget.left <= 0) return null;
  }
  return null;
}
const uninvert = (moves: readonly number[]): number[] => {
  const out = new Array<number>(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + (2 - (m % 3));
  }
  return out;
};
// One improvement step: enumerate phase-1 endpoints at depth d1 in one
// frame and keep any completion strictly shorter than the incumbent.
// The step's node spend (enumeration + phase-2 attempts) is capped so other
// depths and frames keep a share. Returns true on complete enumeration.
function improveD1(frame: Frame, d1: number, st: CubeState, budget: Budget): boolean {
  if (budget.left <= 0) return false;
  const cap = Math.min(budget.left, Math.max(150000, budget.left >> 1));
  const sub: Budget = { left: cap };
  const holder = st.holder;
  const completed = enumPhase1(frame.cube, d1, sub, holder, (path, cp) => {
    if (d1 + pCH[cp] >= holder.len) return false; // corner-only H bound: hopeless
    const endpoint = applyMoves(frame.cube, path);
    const info = phase2LB(endpoint);
    if (d1 + info.lb >= holder.len) return false;
    const second = phase2DFS(info.cp, info.ep, info.sp, holder.len - d1 - 1, sub);
    if (second !== null) keepSolution(st, frame.map(path.concat(second)));
    // Never stop this enumeration merely because an improvement was found.
    // Its return value must represent full coverage.
    return false;
  });
  budget.left -= cap - sub.left;
  return completed;
}
// Frames: three axis orientations, each in normal and inverse form; every
// frame has the same optimal length. frame.map sends a frame solution back
// to original moves.
function makeFrameMap(rot: Rotation, inverse: boolean): (moves: readonly number[]) => number[] {
  const faceMap = rot.sigmaInv;
  if (!inverse) {
    return (moves) => {
      const out = new Array<number>(moves.length);
      for (let i = 0; i < moves.length; i++) {
        const m = moves[i];
        out[i] = faceMap[(m / 3) | 0] * 3 + (m % 3);
      }
      return out;
    };
  }
  return (moves) => {
    const inv = uninvert(moves);
    const out = new Array<number>(inv.length);
    for (let i = 0; i < inv.length; i++) {
      const m = inv[i];
      out[i] = faceMap[(m / 3) | 0] * 3 + (m % 3);
    }
    return out;
  };
}
function newCubeState(cube: Cube): CubeState {
  const frames: Frame[] = [];
  let lb1min = Infinity;
  for (let ri = 0; ri < 3; ri++) {
    const rot = ROTATIONS[ri];
    const base = ri === 0 ? cube : rotCube(cube, rot);
    const inv = inverseCube(base);
    const lbN = phase1LB(base), lbI = phase1LB(inv);
    frames.push({ cube: base, map: makeFrameMap(rot, false), lb1: lbN });
    frames.push({ cube: inv, map: makeFrameMap(rot, true), lb1: lbI });
    lb1min = Math.min(lb1min, lbN, lbI);
  }
  // Every frame is related by a length-preserving transformation, so the
  // MAXIMUM of their valid total-solution lower bounds is also valid:
  // the corner PDB distance of the original cube, each frame's phase-1
  // lower bound, and each frame's corner-perm distance.
  let totalLB = cornerPDBDistance(getCPerm(cube), getTwist(cube));
  for (const frame of frames) {
    totalLB = Math.max(totalLB, frame.lb1, pCP[getCPerm(frame.cube)]);
  }
  return {
    cube, frames,
    holder: { moves: null, len: Infinity },
    totalLB,
    lb1min, started: false,
    coverage: frames.map(() => new Uint8Array(MAX_D1 + 1)),
  };
}
// Improvement over one cube with the given budget: phase-1 depths outer
// loop, frames inner, so a cheap win in any frame is found before any
// expensive depth is attempted. A missing incumbent is (re)tried on every
// call — a failed starter must never permanently abandon a cube.
function solveCube(st: CubeState, budget: Budget): void {
  if (isSolved(st.cube)) { st.holder.moves = []; st.holder.len = 0; st.started = true; return; }
  if (!st.started || st.holder.moves === null) {
    const recovery = st.started;
    st.started = true;
    for (let i = 0; i < st.frames.length; i++) {
      if (budget.left <= 0) break;
      if (st.holder.len <= st.totalLB) break;
      // Prevent one difficult seed frame from consuming the entire
      // starter allocation. Unused budget rolls forward.
      const remainingFrames = st.frames.length - i;
      const cap = Math.min(budget.left, Math.max(1, Math.floor(budget.left / remainingFrames)));
      const sub: Budget = { left: cap };
      const sol = firstSolution(st.frames[i].cube, sub, recovery ? 30 : 25);
      budget.left -= cap - sub.left;
      if (sol !== null) keepSolution(st, st.frames[i].map(sol));
    }
  }
  if (st.holder.moves === null) return;
  search:
  for (let d1 = st.lb1min; d1 <= Math.min(MAX_D1, st.holder.len - 1); d1++) {
    if (st.holder.len <= st.totalLB || budget.left <= 0) break;
    for (let i = 0; i < st.frames.length; i++) {
      if (st.holder.len <= st.totalLB || budget.left <= 0) break search;
      const frame = st.frames[i];
      if (d1 < frame.lb1 || d1 > st.holder.len - 1) continue;
      // A completed search under an older, looser incumbent already
      // covers every raw solution that can beat the current one.
      if (st.coverage[i][d1] === 2) continue;
      const completed = improveD1(frame, d1, st, budget);
      st.coverage[i][d1] = completed ? 2 : 1;
    }
  }
}

// --------------------------------------------------------------------- main
// Pass 1 gives every cube a starter budget; pass 2 spends the remaining
// pool on the cubes not yet at their lower bound, in equal shares with
// rollover, each cube getting one contiguous improvement budget.
function main(): void {
  initTables();
  buildCornerPDB();
  ROTATIONS = [
    makeRotation((x, y, z) => [x, y, z]),
    makeRotation((x, y, z) => [x, z, -y]),
    makeRotation((x, y, z) => [-y, x, z]),
  ];
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir, { withFileTypes: true })
    .filter((entry) => entry.isDirectory())
    .map((entry) => entry.name)
    .sort();
  const states = ids.map((id) => {
    const cube = fromFacelets(readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim());
    return newCubeState(cube);
  });
  let spent = 0;
  for (let idx = 0; idx < ids.length; idx++) {
    const cap = Math.min(PASS1_NODES, TOTAL_NODES - spent);
    if (cap <= 0) break;
    const budget: Budget = { left: cap };
    solveCube(states[idx], budget);
    spent += cap - Math.max(0, budget.left);
  }
  let pool = Math.max(0, TOTAL_NODES - spent);
  for (let idx = 0; idx < ids.length && pool > 0; idx++) {
    const st = states[idx];
    if (st.holder.len <= st.totalLB) continue;
    const left = states.slice(idx).filter((s) => s.holder.len > s.totalLB).length;
    // Never allocate more nodes than actually remain.
    const alloc = Math.min(pool, Math.max(400000, Math.floor(pool / Math.max(1, left))));
    const budget: Budget = { left: alloc };
    solveCube(st, budget);
    pool -= alloc - Math.max(0, budget.left);
  }
  for (let idx = 0; idx < ids.length; idx++) {
    const st = states[idx];
    // Never let one cube sink the whole run: a missing or unverifiable
    // solution is written as an empty (valid-format, 0-point) answer
    // instead, and the failure is reported on stderr.
    const moves = st.holder.moves;
    const verified = moves !== null && moves.length > 0 && isSolved(applyMoves(st.cube, moves));
    const text = verified && moves !== null ? moves.map(moveName).join(' ') + '\n' : '';
    mkdirSync(join(outputDir, ids[idx]), { recursive: true });
    writeFileSync(join(outputDir, ids[idx], 'solution.txt'), text);
    // Deterministic diagnostics (stderr only, never part of solution.txt).
    // Coverage per frame: 0 = unvisited, 1 = interrupted, 2 = complete.
    process.stderr.write(JSON.stringify({
      id: ids[idx], verified,
      moves: verified && moves !== null ? moves.length : null,
      totalLB: st.totalLB,
      coverage: st.coverage.map((row) => Array.from(row)),
    }) + '\n');
  }
}

// Run only when executed directly (node main.ts); importing this module
// (e.g. for the PDB validation harness) must not start a solve.
const isMain = process.argv[1] !== undefined
  && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
