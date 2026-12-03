// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Bit-parallel exact line solving + propagation + full probing + DFS with
// Luby restarts. Work-bounded (never clock-bounded), so runs are deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const UN = 0, FI = 1, EM = 2;
let W = 0, WC = 0;
const WL = 2000000, SC = 150000, MC = 800000, BC = 100000;
let rs = 0;
const rnd = () => { rs = (Math.imul(rs, 1103515245) + 12345) >>> 0; return rs / 4294967296; };
function rp(t) {
  const l = t.trim().split('\n');
  const [w, h] = l[0].split(' ').map(Number);
  const c = (x) => (x.trim() === '0' ? [] : x.trim().split(/\s+/).map(Number));
  return { w, h, r: l.slice(1, 1 + h).map(c), c: l.slice(1 + h, 1 + h + w).map(c) };
}
// Bit-parallel line solver: 96-bit masks (3 x 32-bit words).
const NW = 3, NB = 96, Q = new Uint32Array(2048 * NW);
let qc = 0;
const al = () => { const o = qc; qc += NW; return o; };
const rb = (x) => {
  x = ((x >>> 1) & 0x55555555) | ((x & 0x55555555) << 1);
  x = ((x >>> 2) & 0x33333333) | ((x & 0x33333333) << 2);
  x = ((x >>> 4) & 0x0f0f0f0f) | ((x & 0x0f0f0f0f) << 4);
  x = ((x >>> 8) & 0x00ff00ff) | ((x & 0x00ff00ff) << 8);
  return ((x >>> 16) | (x << 16)) >>> 0;
};
const an = (a, b, o) => { for (let i = 0; i < NW; i++) Q[o + i] = Q[a + i] & Q[b + i]; };
const or = (a, b, o) => { for (let i = 0; i < NW; i++) Q[o + i] = Q[a + i] | Q[b + i]; };
const xr = (a, b, o) => { for (let i = 0; i < NW; i++) Q[o + i] = Q[a + i] ^ Q[b + i]; };
const nt = (a, o) => { for (let i = 0; i < NW; i++) Q[o + i] = ~Q[a + i]; };
const dn = (a, b, o) => { for (let i = 0; i < NW; i++) Q[o + i] = Q[a + i] & ~Q[b + i]; };
const cp = (a, o) => { for (let i = 0; i < NW; i++) Q[o + i] = Q[a + i]; };
const ze = (o) => { for (let i = 0; i < NW; i++) Q[o + i] = 0; };
const ay = (a) => { let r = 0; for (let i = 0; i < NW; i++) r |= Q[a + i]; return r !== 0; };
const te = (a, i) => (Q[a + (i >> 5)] >>> (i & 31)) & 1;
const st = (o, i) => { Q[o + (i >> 5)] |= 1 << (i & 31); };
const on = (o, n) => {
  for (let i = 0; i < NW; i++) {
    const lo = 32 * i;
    if (n >= lo + 32) Q[o + i] = 0xffffffff;
    else if (n <= lo) Q[o + i] = 0;
    else Q[o + i] = ((1 << (n - lo)) - 1) >>> 0;
  }
};
const sh = (a, k, o) => {
  const w = k >> 5, b = k & 31;
  for (let i = NW - 1; i >= 0; i--) {
    let v = 0;
    if (i - w >= 0) {
      v = (Q[a + i - w] << b) >>> 0;
      if (b && i - w - 1 >= 0) v |= Q[a + i - w - 1] >>> (32 - b);
    }
    Q[o + i] = v >>> 0;
  }
};
const sr = (a, k, o) => {
  const w = k >> 5, b = k & 31;
  for (let i = 0; i < NW; i++) {
    let v = 0;
    if (i + w < NW) {
      v = Q[a + i + w] >>> b;
      if (b && i + w + 1 < NW) v |= (Q[a + i + w + 1] << (32 - b)) >>> 0;
    }
    Q[o + i] = v >>> 0;
  }
};
const ad = (a, b, o) => {
  let c = 0;
  for (let i = 0; i < NW; i++) {
    const s = Q[a + i] + Q[b + i] + c;
    Q[o + i] = s >>> 0;
    c = s >= 4294967296 ? 1 : 0;
  }
};
const mi = (a, n, o) => {
  const r = al();
  for (let i = 0; i < NW; i++) Q[r + NW - 1 - i] = rb(Q[a + i]);
  sr(r, NB - 1 - n, o);
};
const fr = (S, M, o) => {
  const E = al(), A = al(), X = al();
  an(S, M, E); ad(M, E, A); xr(A, M, X); or(X, S, o);
};
const rn = (M, c, o) => {
  cp(M, o);
  let l = 1;
  const T = al();
  while (2 * l <= c) { sr(o, l, T); an(o, T, o); l *= 2; }
  if (l < c) { sr(o, c - l, T); an(o, T, o); }
};
const sp = (V, c, o) => {
  cp(V, o);
  let l = 1;
  const T = al();
  while (2 * l <= c) { sh(o, l, T); or(o, T, o); l *= 2; }
  if (l < c) { sh(o, c - l, T); or(o, T, o); }
};
function fw(n, c, k, B, W, S, P, R) {
  const A = al(), M = al(), L = al();
  nt(B, A); nt(W, M);
  const N = al(); on(N, n);
  an(M, N, M);
  on(L, n + 2);
  ze(P); st(P, 0);
  fr(P, A, R);
  an(R, L, R);
  const T1 = al(), T2 = al(), T3 = al();
  for (let j = 0; j < k; j++) {
    const y = c[j];
    rn(M, y, T1);
    sr(A, y, T2);
    an(R + j * NW, T1, T3);
    an(T3, T2, S + j * NW);
    if (!ay(S + j * NW)) return false;
    sh(S + j * NW, y + 1, P + (j + 1) * NW);
    fr(P + (j + 1) * NW, A, R + (j + 1) * NW);
    an(R + (j + 1) * NW, L, R + (j + 1) * NW);
  }
  return te(R + k * NW, n + 1) === 1;
}
let pd = 0;
function sl(cells, n, clue) {
  W++;
  if (W > WC) return 'budget';
  qc = 0;
  const k = clue.length;
  const B = al(), Wm = al();
  ze(B); ze(Wm);
  for (let i = 0; i < n; i++) {
    if (cells[i] === FI) st(B, i);
    else if (cells[i] === EM) st(Wm, i);
  }
  const S = qc; qc += (k + 1) * NW;
  const P = qc; qc += (k + 1) * NW;
  const R = qc; qc += (k + 1) * NW;
  const S2 = qc; qc += (k + 1) * NW;
  const P2 = qc; qc += (k + 1) * NW;
  const R2 = qc; qc += (k + 1) * NW;
  if (!fw(n, clue, k, B, Wm, S, P, R)) return false;
  const rc = clue.slice().reverse();
  const N = al(), L1 = al();
  on(N, n); on(L1, n + 1);
  const Bm = al(), Wm2 = al();
  mi(B, n, Bm); sr(Bm, 1, Bm);
  mi(Wm, n, Wm2); sr(Wm2, 1, Wm2);
  if (!fw(n, rc, k, Bm, Wm2, S2, P2, R2)) return false;
  const A = al(), Am = al();
  nt(B, A); nt(Bm, Am);
  const bB = al(), bW = al();
  ze(bB); ze(bW);
  const T = al(), V = al(), Sp = al(), G = al(), G2 = al(), H = al();
  for (let j = 0; j < k; j++) {
    an(R2 + (k - 1 - j) * NW, L1, T);
    mi(T, n, T);
    sr(T, clue[j], T);
    an(S + j * NW, T, V);
    sp(V, clue[j], Sp);
    or(bB, Sp, bB);
  }
  for (let j = 0; j <= k; j++) {
    if (j === 0) cp(R, G);
    else { sr(P + j * NW, 1, T); or(T, R + j * NW, G); }
    an(G, A, G); an(G, N, G);
    const m = k - j;
    if (m === 0) cp(R2, G2);
    else { sr(P2 + m * NW, 1, T); or(T, R2 + m * NW, G2); }
    an(G2, Am, G2); an(G2, N, G2);
    mi(G2, n, H); sr(H, 1, H);
    an(G, H, T); or(bW, T, bW);
  }
  const oB = al(), oW = al();
  dn(N, bW, oB); dn(N, bB, oW);
  const X = al();
  an(oB, oW, X); if (ay(X)) return false;
  an(oB, Wm, X); if (ay(X)) return false;
  an(oW, B, X); if (ay(X)) return false;
  let ch = false;
  for (let i = 0; i < n; i++) {
    if (cells[i] === UN) {
      if (te(oB, i)) { cells[i] = FI; ch = true; pd++; }
      else if (te(oW, i)) { cells[i] = EM; ch = true; pd++; }
    }
  }
  return ch ? 'changed' : true;
}
// ---- propagation ----------------------------------------------------------
const lb = new Int8Array(128);
let lv = null, gB = null, gW = null, pL = null, pV = null, vr = 0;
let tc = null, ts = null, te2 = 0;
const bm = (l) => { lv[l] = ++vr; };
function pg(p, g, sd, tr, th) {
  const { w: Wd, h: H, r, c } = p;
  pd = 0;
  const q = [];
  let qh = 0;
  const iq = new Uint8Array(H + Wd);
  if (sd) { for (const i of sd) { q.push(i); iq[i] = 1; } }
  else { for (let i = 0; i < H + Wd; i++) { q.push(i); iq[i] = 1; } }
  const ep = th ? ++te2 : 0;
  while (qh < q.length) {
    const li = q[qh++];
    iq[li] = 0;
    if (th && ts[li] !== ep) { ts[li] = ep; th.push(li); }
    let n, cl, of, st2;
    if (li < H) { n = Wd; cl = r[li]; of = li * Wd; st2 = 1; }
    else { n = H; cl = c[li - H]; of = li - H; st2 = Wd; }
    for (let i = 0; i < n; i++) lb[i] = g[of + i * st2];
    const x = sl(lb, n, cl);
    if (x === false) return false;
    if (x === 'budget') return 'budget';
    if (x === 'changed') {
      if (tr) bm(li);
      for (let i = 0; i < n; i++) {
        const v = lb[i];
        if (g[of + i * st2] !== v) {
          g[of + i * st2] = v;
          const o2 = li < H ? H + i : i;
          if (tr) bm(o2);
          if (!iq[o2]) { q.push(o2); iq[o2] = 1; }
        }
      }
    }
  }
  return true;
}
const cu = (g) => { let c = 0; for (let i = 0; i < g.length; i++) if (g[i] === UN) c++; return c; };
function ac(p, g, s) {
  const { w: Wd, h: H } = p;
  for (let i = 0; i < g.length; i++) {
    if (g[i] !== s[i]) {
      g[i] = s[i];
      bm((i / Wd) | 0);
      bm(H + (i % Wd));
    }
  }
}
const pv = (pos) => {
  const L = pL[pos];
  if (!L) return false;
  const V = pV[pos];
  for (let i = 0; i < L.length; i++) if (lv[L[i]] !== V[i]) return false;
  return true;
};
// ---- full probing ---------------------------------------------------------
function pp(p, g) {
  const { w: Wd, h: H } = p;
  let ch = false;
  for (let pos = 0; pos < g.length; pos++) {
    if (g[pos] !== UN) continue;
    if (pv(pos)) continue;
    const row = (pos / Wd) | 0, col = pos % Wd;
    const th = [];
    const c1 = g.slice(); c1[pos] = FI;
    const o1 = pg(p, c1, [row, H + col], false, th);
    const d1 = pd;
    const c2 = g.slice(); c2[pos] = EM;
    const o2 = pg(p, c2, [row, H + col], false, th);
    const d2 = pd;
    if (o1 === 'budget' || o2 === 'budget') return 'budget';
    pL[pos] = th;
    pV[pos] = th.map((l) => lv[l]);
    gB[pos] = 1 + d1;
    gW[pos] = 1 + d2;
    if (!o1 && !o2) return 'contradiction';
    if (!o1) { ac(p, g, c2); ch = true; continue; }
    if (!o2) { ac(p, g, c1); ch = true; continue; }
    let an2 = false;
    for (let i = 0; i < g.length; i++) {
      if (g[i] === UN && c1[i] !== UN && c1[i] === c2[i]) {
        g[i] = c1[i];
        bm((i / Wd) | 0);
        bm(H + (i % Wd));
        an2 = true;
      }
    }
    if (an2) ch = true;
  }
  return ch ? 'changed' : 'stuck';
}
function pf(p, g, sd) {
  const x = pg(p, g, sd, true, null);
  if (x === false) return 'contradiction';
  if (x === 'budget') return 'budget';
  for (;;) {
    if (cu(g) === 0) return 'solved';
    const sn = lv.slice();
    const r = pp(p, g);
    if (r === 'contradiction' || r === 'budget') return r;
    if (r === 'stuck') return 'stuck';
    const ch = [];
    for (let l = 0; l < lv.length; l++) if (lv[l] !== sn[l]) ch.push(l);
    const x2 = pg(p, g, ch, true, null);
    if (x2 === false) return 'contradiction';
    if (x2 === 'budget') return 'budget';
  }
}
// ---- depth-first search ---------------------------------------------------
let nd = 0, nc = 0, rn2 = 0;
function cc(p, g) {
  let best = -1, bs = -1;
  const nz = rn2 >= 2 ? 0.15 : 0;
  for (let pos = 0; pos < g.length; pos++) {
    if (g[pos] !== UN) continue;
    const a = gB[pos], b = gW[pos];
    let s = Math.min(a, b) + 1.85 * Math.log(1 + Math.abs(a - b));
    if (nz > 0) s *= 1 + nz * rnd();
    if (s > bs) { bs = s; best = pos; }
  }
  return best;
}
const fv = (cl) => {
  if (rn2 === 0) return EM;
  if (rn2 === 1) return FI;
  return gB[cl] >= gW[cl] ? FI : EM;
};
function df(p, g, sd) {
  nd++;
  if (nd > nc) return 'cap';
  if (W > WC) return 'budget';
  const x = pf(p, g, sd);
  if (x === 'solved') return true;
  if (x === 'contradiction') return false;
  if (x === 'budget') return 'budget';
  const cl = cc(p, g);
  if (cl < 0) return true;
  const sL = pL.slice(), sV = pV.slice(), sB = gB.slice(), sW = gW.slice();
  const { w: Wd, h: H } = p;
  const row = (cl / Wd) | 0, col = cl % Wd;
  const v0 = fv(cl);
  for (let k = 0; k < 2; k++) {
    const v = k === 0 ? v0 : (v0 === FI ? EM : FI);
    const ch = g.slice();
    ch[cl] = v;
    bm(row); bm(H + col);
    const r = df(p, ch, [row, H + col]);
    if (r === true) { g.set(ch); return true; }
    if (r === 'cap' || r === 'budget') return r;
    pL = sL.slice(); pV = sV.slice();
    gB.set(sB); gW.set(sW);
  }
  return false;
}
const lb2 = (n) => {
  let k = 1;
  while ((1 << k) - 1 < n) k++;
  if ((1 << k) - 1 === n) return 1 << (k - 1);
  return lb2(n - (1 << (k - 1)) + 1);
};
// ---- driver -----------------------------------------------------------------
function sp2(p, id, pi) {
  const { w: Wd, h: H } = p;
  const L = H + Wd, tt = Wd * H;
  lv = new Int32Array(L);
  gB = new Int32Array(tt);
  gW = new Int32Array(tt);
  pL = new Array(tt).fill(null);
  pV = new Array(tt).fill(null);
  ts = new Int32Array(L);
  te2 = 0;
  vr = 0;
  rs = (0x9e3779b9 ^ Math.imul(pi + 1, 2654435761)) >>> 0;
  const sd = Math.max(Wd, H);
  const pc = sd <= 30 ? SC : sd <= 50 ? MC : BC;
  WC = Math.min(WL, W + pc);
  const base = new Int8Array(tt);
  const r0 = pf(p, base, null);
  if (r0 === 'solved' || r0 === 'contradiction' || r0 === 'budget') return base;
  for (rn2 = 0; rn2 < 60; rn2++) {
    if (W > WC) break;
    nd = 0;
    nc = 300 * lb2(rn2 + 1);
    const g = base.slice();
    const r = df(p, g, null);
    if (r === true) return g;
    if (r === 'budget') break;
  }
  return base;
}
for (const [pi, id] of readdirSync(I).sort().entries()) {
  const p = rp(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = sp2(p, id, pi);
  const out = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += g[y * p.w + x] === FI ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
