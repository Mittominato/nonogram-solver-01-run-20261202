// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Written from scratch in this session. Engine:
//   1. Exact line solving by forward/backward dynamic programming
//      (a cell is forced when every consistent placement agrees on it).
//   2. Propagation to a fixed point over dirty rows and columns.
//   3. Full probing: every unknown cell is tried both ways; a branch that
//      contradicts fixes the cell, and cells both branches agree on are
//      kept (the intersection of the two fixpoints). Probes whose row and
//      column have not changed since their last probe are skipped.
//   4. Depth-first search that re-probes at every node, branches on the
//      cell with the best probing gains (LalaFrogKK-style score), and
//      restarts on a Luby schedule with alternating value order and
//      fixed-seed noise. The search budget is counted in work (line
//      solves), never in wall clock time, so two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell states.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget, counted in line solves, shared by all puzzles.
let work = 0;
let workCap = 0;
const WORK_LIMIT = 900000;
const PUZZLE_CAP = 150000;

// Deterministic PRNG (fixed-seed LCG: no clock, no environment input).
let rngState = 0;
function rnd() {
  rngState = (Math.imul(rngState, 1103515245) + 12345) >>> 0;
  return rngState / 4294967296;
}

// ---- puzzle parsing -------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---- exact line solving ---------------------------------------------------
// Solves one line in place. `cells` is an Int8Array of length n holding
// UNKNOWN/FILLED/EMPTY, `clue` the block lengths. Returns false on
// contradiction, 'budget' when the work cap is hit, 'changed' when it
// forced cells, true otherwise. propDelta counts the cells it fixed.

// Scratch buffers, sized for the largest line we will ever see (70).
const MAXN = 128;
const MAXK = 64;
const F = new Uint8Array((MAXK + 1) * (MAXN + 1));
const G = new Uint8Array((MAXK + 1) * (MAXN + 1));
const CAN_FILL = new Uint8Array(MAXN);
const PE = new Int16Array(MAXN + 1);
let propDelta = 0;

function solveLine(cells, n, clue) {
  work++;
  if (work > workCap) return 'budget';
  const k = clue.length;
  const S = MAXN + 1;
  PE[0] = 0;
  for (let i = 0; i < n; i++) PE[i + 1] = PE[i] + (cells[i] === EMPTY ? 1 : 0);
  // Forward: F[j*S+i] = first j blocks fit in cells [0, i).
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] && cells[i - 1] !== FILLED ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const base = j * S, prev = (j - 1) * S;
    F[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = F[base + i - 1] && cells[i - 1] !== FILLED ? 1 : 0;
      if (!v) {
        const s = i - b;
        if (s >= 0 && PE[i] - PE[s] === 0) {
          if (j === 1) {
            if (F[s]) v = 1;
          } else if (s > 0 && cells[s - 1] !== FILLED && F[prev + s - 1]) {
            v = 1;
          }
        }
      }
      F[base + i] = v;
    }
  }
  if (!F[k * S + n]) return false; // no placement at all: contradiction
  // Backward: G[j*S+i] = blocks j..k-1 fit in cells [i, n).
  const kbase = k * S;
  G[kbase + n] = 1;
  for (let i = n - 1; i >= 0; i--) G[kbase + i] = G[kbase + i + 1] && cells[i] !== FILLED ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const b = clue[j];
    const base = j * S, next = (j + 1) * S;
    G[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = G[base + i + 1] && cells[i] !== FILLED ? 1 : 0;
      if (!v) {
        const e = i + b;
        if (e <= n && PE[e] - PE[i] === 0) {
          if (j === k - 1) {
            if (G[kbase + e]) v = 1;
          } else if (e < n && cells[e] !== FILLED && G[next + e + 1]) {
            v = 1;
          }
        }
      }
      G[base + i] = v;
    }
  }
  // Which cells can be filled in some consistent placement?
  CAN_FILL.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    const prev = j * S, next = (j + 1) * S;
    for (let s = 0; s + b <= n; s++) {
      if (PE[s + b] - PE[s] !== 0) continue;
      let ok;
      if (j === 0) ok = F[s];
      else ok = s > 0 && cells[s - 1] !== FILLED && F[prev + s - 1];
      if (!ok) continue;
      const e = s + b;
      if (j === k - 1) ok = G[kbase + e];
      else ok = e < n && cells[e] !== FILLED && G[next + e + 1];
      if (!ok) continue;
      for (let i = s; i < e; i++) CAN_FILL[i] = 1;
    }
  }
  let changed = false;
  for (let i = 0; i < n; i++) {
    let ce = 0;
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (F[j * S + i] && G[j * S + i + 1]) { ce = 1; break; }
      }
    }
    if (cells[i] === UNKNOWN) {
      if (CAN_FILL[i] && !ce) { cells[i] = FILLED; changed = true; propDelta++; }
      else if (!CAN_FILL[i] && ce) { cells[i] = EMPTY; changed = true; propDelta++; }
      else if (!CAN_FILL[i] && !ce) return false; // contradiction
    }
  }
  return changed ? 'changed' : true;
}

// ---- propagation ----------------------------------------------------------

const lineBuf = new Int8Array(MAXN);
// Per-puzzle probing state, set up by solvePuzzle.
let lineVer = null; // Int32Array(L): version of each line's cell state
let cellRV = null; // Int32Array(total): row version at a cell's last probe
let cellCV = null; // Int32Array(total): column version at a cell's last probe
let gainB = null; // Int32Array(total): cells fixed by probing black
let gainW = null; // Int32Array(total): cells fixed by probing white
let ver = 0;

function bump(l) {
  lineVer[l] = ++ver;
}

// Run dirty lines to a fixed point. `seeds` null = all lines; otherwise the
// lines to start from (valid only when the rest is already at a fixpoint).
// `track` bumps line versions for changed lines (real grid only, never for
// probe copies). Returns true, false (contradiction) or 'budget'.
// propDelta counts the cells fixed by this call.
function propagate(p, grid, seeds, track) {
  const { width: W, height: H, rows, cols } = p;
  propDelta = 0;
  const q = [];
  let qh = 0;
  const inQ = new Uint8Array(H + W);
  if (seeds) {
    for (const i of seeds) { q.push(i); inQ[i] = 1; }
  } else {
    for (let i = 0; i < H + W; i++) { q.push(i); inQ[i] = 1; }
  }
  while (qh < q.length) {
    const li = q[qh++];
    inQ[li] = 0;
    let n, clue, off, stride;
    if (li < H) { n = W; clue = rows[li]; off = li * W; stride = 1; }
    else { n = H; clue = cols[li - H]; off = li - H; stride = W; }
    for (let i = 0; i < n; i++) lineBuf[i] = grid[off + i * stride];
    const r = solveLine(lineBuf, n, clue);
    if (r === false) return false;
    if (r === 'budget') return 'budget';
    if (r === 'changed') {
      if (track) bump(li);
      for (let i = 0; i < n; i++) {
        const v = lineBuf[i];
        if (grid[off + i * stride] !== v) {
          grid[off + i * stride] = v;
          const other = li < H ? H + i : i;
          if (track) bump(other);
          if (!inQ[other]) { q.push(other); inQ[other] = 1; }
        }
      }
    }
  }
  return true;
}

function countUnknown(grid) {
  let c = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) c++;
  return c;
}

// Copy src into grid, bumping versions for every line whose cells changed.
function applyCopy(p, grid, src) {
  const { width: W, height: H } = p;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== src[i]) {
      grid[i] = src[i];
      bump((i / W) | 0);
      bump(H + (i % W));
    }
  }
}

// ---- full probing ---------------------------------------------------------
// One pass over the unknown cells. Returns 'solved', 'contradiction',
// 'budget', or 'changed'/'stuck'. Applies every fix and intersection it
// finds to the grid immediately.
function probePass(p, grid) {
  const { width: W, height: H } = p;
  let changed = false;
  for (let pos = 0; pos < grid.length; pos++) {
    if (grid[pos] !== UNKNOWN) continue;
    const row = (pos / W) | 0, col = pos % W;
    if (cellRV[pos] === lineVer[row] && cellCV[pos] === lineVer[H + col]) continue;
    const c1 = grid.slice(); c1[pos] = FILLED;
    const ok1 = propagate(p, c1, [row, H + col], false);
    const d1 = propDelta;
    const c2 = grid.slice(); c2[pos] = EMPTY;
    const ok2 = propagate(p, c2, [row, H + col], false);
    const d2 = propDelta;
    if (ok1 === 'budget' || ok2 === 'budget') return 'budget';
    cellRV[pos] = lineVer[row];
    cellCV[pos] = lineVer[H + col];
    gainB[pos] = 1 + d1;
    gainW[pos] = 1 + d2;
    if (!ok1 && !ok2) return 'contradiction';
    if (!ok1) { applyCopy(p, grid, c2); changed = true; continue; }
    if (!ok2) { applyCopy(p, grid, c1); changed = true; continue; }
    let any = false;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && c1[i] !== UNKNOWN && c1[i] === c2[i]) {
        grid[i] = c1[i];
        bump((i / W) | 0);
        bump(H + (i % W));
        any = true;
      }
    }
    if (any) changed = true;
  }
  return changed ? 'changed' : 'stuck';
}

// Probe to a fixed point. Returns 'solved', 'contradiction', 'budget',
// or 'stuck' (probing learned nothing new).
function probeFixpoint(p, grid) {
  for (;;) {
    const pr = propagate(p, grid, null, true);
    if (pr === false) return 'contradiction';
    if (pr === 'budget') return 'budget';
    if (countUnknown(grid) === 0) return 'solved';
    const r = probePass(p, grid);
    if (r === 'contradiction' || r === 'budget') return r;
    if (r === 'stuck') return 'stuck';
  }
}

// ---- depth-first search -----------------------------------------------------

let nodes = 0;
let nodeCap = 0;
let runNo = 0;

function chooseCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1, bestScore = -1;
  const noise = runNo >= 2 ? 0.15 : 0;
  for (let pos = 0; pos < grid.length; pos++) {
    if (grid[pos] !== UNKNOWN) continue;
    const a = gainB[pos], b = gainW[pos];
    let score = Math.min(a, b) + 1.85 * Math.log(1 + Math.abs(a - b));
    if (noise > 0) score *= 1 + noise * rnd();
    if (score > bestScore) { bestScore = score; best = pos; }
  }
  return best;
}

function firstValue(cell) {
  if (runNo === 0) return EMPTY;
  if (runNo === 1) return FILLED;
  return gainB[cell] >= gainW[cell] ? FILLED : EMPTY;
}

// DFS with probing at every node. Returns true (solved), false
// (contradiction), 'cap' (this run's node budget spent) or 'budget'.
function dfs(p, grid, depth) {
  nodes++;
  if (nodes > nodeCap) return 'cap';
  if (work > workCap) return 'budget';
  const ps = probeFixpoint(p, grid);
  if (ps === 'solved') return true;
  if (ps === 'contradiction') return false;
  if (ps === 'budget') return 'budget';
  const cell = chooseCell(p, grid);
  if (cell < 0) return true;
  // Snapshot the probing info: the first child's probing must not leak
  // into the second child's branch.
  const saveRV = cellRV.slice(), saveCV = cellCV.slice();
  const saveGB = gainB.slice(), saveGW = gainW.slice();
  const { width: W, height: H } = p;
  const row = (cell / W) | 0, col = cell % W;
  const v0 = firstValue(cell);
  for (let k = 0; k < 2; k++) {
    const v = k === 0 ? v0 : (v0 === FILLED ? EMPTY : FILLED);
    const child = grid.slice();
    child[cell] = v;
    bump(row);
    bump(H + col);
    const r = dfs(p, child, depth + 1);
    if (r === true) { grid.set(child); return true; }
    if (r === 'cap' || r === 'budget') return r;
    cellRV.set(saveRV); cellCV.set(saveCV);
    gainB.set(saveGB); gainW.set(saveGW);
  }
  return false;
}

// Luby restart sequence: 1, 1, 2, 1, 1, 2, 4, ...
function luby(n) {
  let k = 1;
  while ((1 << k) - 1 < n) k++;
  if ((1 << k) - 1 === n) return 1 << (k - 1);
  return luby(n - (1 << (k - 1)) + 1);
}

// ---- driver -----------------------------------------------------------------

function solvePuzzle(p, id, pi) {
  const { width: W, height: H } = p;
  const L = H + W;
  const total = W * H;
  lineVer = new Int32Array(L);
  cellRV = new Int32Array(total).fill(-1);
  cellCV = new Int32Array(total).fill(-1);
  gainB = new Int32Array(total);
  gainW = new Int32Array(total);
  ver = 0;
  rngState = (0x9e3779b9 ^ Math.imul(pi + 1, 2654435761)) >>> 0;
  workCap = Math.min(WORK_LIMIT, work + PUZZLE_CAP);
  const base = new Int8Array(total);
  const pr = propagate(p, base, null, true);
  if (process.env.DEBUG) console.error(id, W + 'x' + H, 'propagate=', pr, 'work=', work, 'unknown=', countUnknown(base));
  if (pr !== true || countUnknown(base) === 0) return base;
  const r0 = probeFixpoint(p, base);
  if (process.env.DEBUG) console.error(id, 'root probe=', r0, 'work=', work, 'unknown=', countUnknown(base));
  if (r0 === 'solved' || r0 === 'contradiction' || r0 === 'budget') return base;
  for (runNo = 0; runNo < 60; runNo++) {
    if (work > workCap) break;
    nodes = 0;
    nodeCap = 300 * luby(runNo + 1);
    const grid = base.slice();
    const w0 = work;
    const r = dfs(p, grid, 0);
    if (process.env.DEBUG) console.error(id, 'run', runNo, 'nodes', nodeCap, 'dfs=', r, 'work=', work - w0, 'unknown=', countUnknown(grid));
    if (r === true) return grid;
    if (r === 'budget') break;
  }
  return base; // best effort: a valid-format partial grid
}

for (const [pi, id] of readdirSync(I).sort().entries()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p, id, pi);
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
