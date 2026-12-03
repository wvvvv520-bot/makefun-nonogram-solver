// Nonogram solver: exact line solving (forward/backward DP) to a fixed point,
// then depth-first search. At each search node the most constrained line is
// probed: every one of its completions is tried with full propagation, the
// survivors are intersected (cells all survivors agree on are forced), and the
// search branches only over the surviving completions. Deterministic: work is
// budgeted in line solves, the wall clock is never read, so two runs write the
// same bytes.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt)
// Local test: MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets (line solves). A puzzle that exhausts its budget
// is answered with its partial grid (unknown cells written '.'), a validly
// formatted answer worth 0 for that instance but keeping the run passing.
const PER_PUZZLE_BUDGET = 150000;
const WHOLE_SET_BUDGET = 500000;
const PROBE_BUDGET = 100000;
// Cap on completions counted / probed for one line.
const COUNT_CAP = 512;
const PROBE_CAP = 256;

let work = 0; // line solves spent across the whole set

// ---------- line solving ----------
function makeScratch(L, k) {
  return {
    emptyBefore: new Int32Array(L + 1),
    filledBefore: new Int32Array(L + 1),
    fwd: new Uint8Array((k + 1) * (L + 1)),
    bwd: new Uint8Array((k + 1) * (L + 2)),
    canEmpty: new Uint8Array(L),
    fillMark: new Int32Array(L + 1),
  };
}

function fillPrefix(line, s) {
  const L = line.length;
  for (let i = 0; i < L; i++) {
    s.emptyBefore[i + 1] = s.emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    s.filledBefore[i + 1] = s.filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
}

function buildFwdBwd(line, clue, s) {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, fwd, bwd } = s;
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const st = i - len;
      if (!ok && st >= 0 && noEmpty(st, i)) {
        if (j === 1) ok = fwd[st] === 1;
        else ok = st >= 1 && line[st - 1] !== FILLED && fwd[prev + st - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  return true;
}

// Solve one line exactly. Writes forced cells back into `line`.
// Returns -1 on contradiction, else the number of cells newly decided.
function solveLine(line, clue, s) {
  const L = line.length;
  const k = clue.length;
  fillPrefix(line, s);
  if (!buildFwdBwd(line, clue, s)) return -1;
  const { fwd, bwd, canEmpty, fillMark } = s;
  const W1 = L + 1;
  const W2 = L + 2;
  canEmpty.fill(0);
  fillMark.fill(0);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (s.emptyBefore[st + len] - s.emptyBefore[st] !== 0) continue;
      const left = j === 0 ? fwd[st] === 1 : st >= 1 && line[st - 1] !== FILLED && fwd[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[st]++;
      fillMark[e]--;
    }
  }
  let decided = 0;
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canFill = run > 0;
    const canEmp = canEmpty[c] === 1;
    if (line[c] === UNKNOWN) {
      if (!canFill && !canEmp) return -1;
      if (canFill && !canEmp) { line[c] = FILLED; decided++; }
      else if (canEmp && !canFill) { line[c] = EMPTY; decided++; }
    }
  }
  return decided;
}

// Count completions of a line (capped at cap). 0 = contradiction.
function countLine(line, clue, cap, cs) {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, cnt } = cs;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += cnt[base + i - 1];
      const st = i - len;
      if (st >= 0 && noEmpty(st, i)) {
        if (j === 1) v += cnt[st];
        else if (st >= 1 && line[st - 1] !== FILLED) v += cnt[prev + st - 1];
      }
      cnt[base + i] = v > cap ? cap : v;
    }
  }
  return cnt[k * W1 + L];
}

// Enumerate completions of a line as arrays of block starts (at most cap).
function enumLine(line, clue, cap, s) {
  const L = line.length;
  const k = clue.length;
  fillPrefix(line, s);
  if (!buildFwdBwd(line, clue, s)) return [];
  const { fwd, bwd, emptyBefore } = s;
  const W1 = L + 1;
  const W2 = L + 2;
  const out = [];
  const starts = new Int32Array(k);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) { out.push(Array.from(starts)); return; }
    const len = clue[j];
    for (let st = pos; st + len <= L; st++) {
      if (emptyBefore[st + len] - emptyBefore[st] !== 0) continue;
      const left = j === 0 ? fwd[st] === 1 : st >= 1 && line[st - 1] !== FILLED && fwd[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      starts[j] = st;
      rec(j + 1, e + 1);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------- puzzle solving ----------
// Whether a full grid satisfies every clue.
function verifyGrid(W, H, rows, cols, g) {
  for (let y = 0; y < H; y++) {
    let run = 0, bi = 0;
    for (let x = 0; x < W; x++) {
      if (g[y * W + x] === FILLED) run++;
      else if (run > 0) { if (run !== rows[y][bi++]) return false; run = 0; }
    }
    if (run > 0) { if (run !== rows[y][bi++]) return false; }
    if (bi !== rows[y].length) return false;
  }
  for (let x = 0; x < W; x++) {
    let run = 0, bi = 0;
    for (let y = 0; y < H; y++) {
      if (g[y * W + x] === FILLED) run++;
      else if (run > 0) { if (run !== cols[x][bi++]) return false; run = 0; }
    }
    if (run > 0) { if (run !== cols[x][bi++]) return false; }
    if (bi !== cols[x].length) return false;
  }
  return true;
}

function solvePuzzle(W, H, rows, cols, budget) {
  const N = W * H;
  const grid = new Int8Array(N);
  const rowScratch = [];
  const colScratch = [];
  for (let y = 0; y < H; y++) rowScratch.push(makeScratch(W, rows[y].length));
  for (let x = 0; x < W; x++) colScratch.push(makeScratch(H, cols[x].length));
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const maxL = Math.max(W, H);
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const countScratch = {
    emptyBefore: new Int32Array(maxL + 1),
    filledBefore: new Int32Array(maxL + 1),
    cnt: new Float64Array((maxK + 1) * (maxL + 1)),
  };
  const queue = [];
  let spent = 0;

  // Propagate on grid g (mutated in place). `seeds` is the list of line ids
  // (rows 0..H-1, columns H..H+W-1) to start from; null seeds every line.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  function propagate(g, seeds) {
    const dirtyR = new Uint8Array(H);
    const dirtyC = new Uint8Array(W);
    let qh = 0;
    queue.length = 0;
    if (seeds) {
      for (const id of seeds) {
        if (id < H) { if (!dirtyR[id]) { dirtyR[id] = 1; queue.push(id); } }
        else if (!dirtyC[id - H]) { dirtyC[id - H] = 1; queue.push(id); }
      }
    } else {
      for (let y = 0; y < H; y++) { dirtyR[y] = 1; queue.push(y); }
      for (let x = 0; x < W; x++) { dirtyC[x] = 1; queue.push(H + x); }
    }
    while (qh < queue.length) {
      const id = queue[qh++];
      if (id < H) {
        const y = id;
        dirtyR[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) { rowBuf[x] = g[y * W + x]; if (rowBuf[x] === UNKNOWN) unk++; }
        if (unk === 0) continue;
        if (++spent > budget || ++work > WHOLE_SET_BUDGET) return 'budget';
        const d = solveLine(rowBuf, rows[y], rowScratch[y]);
        if (d < 0) return 'contradiction';
        if (d > 0) {
          for (let x = 0; x < W; x++) {
            if (g[y * W + x] !== rowBuf[x]) {
              g[y * W + x] = rowBuf[x];
              if (!dirtyC[x]) { dirtyC[x] = 1; queue.push(H + x); }
            }
          }
        }
      } else {
        const x = id - H;
        dirtyC[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) { colBuf[y] = g[y * W + x]; if (colBuf[y] === UNKNOWN) unk++; }
        if (unk === 0) continue;
        if (++spent > budget || ++work > WHOLE_SET_BUDGET) return 'budget';
        const d = solveLine(colBuf, cols[x], colScratch[x]);
        if (d < 0) return 'contradiction';
        if (d > 0) {
          for (let y = 0; y < H; y++) {
            if (g[y * W + x] !== colBuf[y]) {
              g[y * W + x] = colBuf[y];
              if (!dirtyR[y]) { dirtyR[y] = 1; queue.push(y); }
            }
          }
        }
      }
    }
    for (let i = 0; i < N; i++) if (g[i] === UNKNOWN) return 'stuck';
    // Fully decided lines were skipped above, so a full grid must be verified
    // against every clue before it counts as solved.
    return verifyGrid(W, H, rows, cols, g) ? 'solved' : 'contradiction';
  }

  // Cell probing on grid g (mutated in place): each unknown cell is tried
  // both ways with incremental propagation; a value that contradicts is ruled
  // out, and cells both trials agree on are forced. Repeats while a pass
  // moves anything. Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  // `cap` bounds the line solves probing may spend.
  function probe(g, cap) {
    const probeStart = spent;
    const st0 = propagate(g, null);
    if (st0 !== 'stuck') return st0;
    const trialA = new Int8Array(N);
    const trialB = new Int8Array(N);
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < N; cell++) {
        if (g[cell] !== UNKNOWN) continue;
        if (spent - probeStart > cap || work > WHOLE_SET_BUDGET) return 'budget';
        const y = (cell / W) | 0;
        const x = cell % W;
        trialA.set(g);
        trialA[cell] = FILLED;
        const sa = propagate(trialA, [y, H + x]);
        if (sa === 'budget') return 'budget';
        if (sa === 'solved') { g.set(trialA); return 'solved'; }
        trialB.set(g);
        trialB[cell] = EMPTY;
        const sb = propagate(trialB, [y, H + x]);
        if (sb === 'budget') return 'budget';
        if (sb === 'solved' && sa === 'contradiction') { g.set(trialB); return 'solved'; }
        if (sa === 'contradiction' && sb === 'contradiction') return 'contradiction';
        if (sa === 'contradiction') { g.set(trialB); moved = true; continue; }
        if (sb === 'contradiction') { g.set(trialA); moved = true; continue; }
        // Neither contradicts: fix the cells both trials agree on.
        let changed = false;
        for (let i = 0; i < N; i++) {
          if (g[i] === UNKNOWN && trialA[i] !== UNKNOWN && trialA[i] === trialB[i]) {
            g[i] = trialA[i];
            changed = true;
          }
        }
        if (changed) {
          moved = true;
          const st = propagate(g, null);
          if (st !== 'stuck') return st;
        }
      }
    }
    return 'stuck';
  }

  // Apply one line placement to a grid copy.
  function applyPlacement(g, isRow, idx, clue, starts) {
    if (isRow) {
      const y = idx;
      for (let x = 0; x < W; x++) g[y * W + x] = EMPTY;
      for (let j = 0; j < clue.length; j++)
        for (let t = 0; t < clue[j]; t++) g[y * W + starts[j] + t] = FILLED;
    } else {
      const x = idx;
      for (let y = 0; y < H; y++) g[y * W + x] = EMPTY;
      for (let j = 0; j < clue.length; j++)
        for (let t = 0; t < clue[j]; t++) g[(starts[j] + t) * W + x] = FILLED;
    }
  }

  // Pick the line with the fewest completions (> 1). Returns null if none.
  function pickLine(g) {
    let best = null;
    for (let y = 0; y < H; y++) {
      let unk = 0;
      for (let x = 0; x < W; x++) if (g[y * W + x] === UNKNOWN) unk++;
      if (!unk) continue;
      if (best && unk > best.unk + 4) continue; // skip clearly less constrained rows
      for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x];
      const c = countLine(rowBuf, rows[y], COUNT_CAP, countScratch);
      if (c <= 1) continue;
      if (!best || c < best.count || (c === best.count && unk < best.unk))
        best = { isRow: true, idx: y, count: c, unk };
      if (c === 2) break;
    }
    if (!best || best.count > 2) {
      for (let x = 0; x < W; x++) {
        let unk = 0;
        for (let y = 0; y < H; y++) if (g[y * W + x] === UNKNOWN) unk++;
        if (!unk) continue;
        if (best && unk > best.unk + 4) continue;
        for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x];
        const c = countLine(colBuf, cols[x], COUNT_CAP, countScratch);
        if (c <= 1) continue;
        if (!best || c < best.count || (c === best.count && unk < best.unk))
          best = { isRow: false, idx: x, count: c, unk };
        if (c === 2) break;
      }
    }
    return best;
  }

  function search(g) {
    const st = propagate(g, null);
    if (st === 'solved') return g;
    if (st !== 'stuck') return null;
    const best = pickLine(g);
    if (!best) return null;
    const clue = best.isRow ? rows[best.idx] : cols[best.idx];
    const L = best.isRow ? W : H;
    const buf = best.isRow ? rowBuf : colBuf;
    if (best.isRow) for (let x = 0; x < W; x++) buf[x] = g[best.idx * W + x];
    else for (let y = 0; y < H; y++) buf[y] = g[y * W + best.idx];
    if (best.count > PROBE_CAP) {
      // Too many completions to probe: branch on one unknown cell instead.
      let cell = -1;
      for (let i = 0; i < L; i++) if (buf[i] === UNKNOWN) { cell = i; break; }
      if (cell < 0) return null;
      for (const v of [FILLED, EMPTY]) {
        const child = g.slice();
        if (best.isRow) child[best.idx * W + cell] = v;
        else child[cell * W + best.idx] = v;
        const r = search(child);
        if (r) return r;
        if (spent > budget || work > WHOLE_SET_BUDGET) return null;
      }
      return null;
    }
    const scratch = best.isRow ? rowScratch[best.idx] : colScratch[best.idx];
    const placements = enumLine(buf, clue, PROBE_CAP, scratch);
    if (placements.length === 0) return null;
    // Probe: try every completion with full propagation.
    const survivors = [];
    const perp = [];
    if (best.isRow) for (let x = 0; x < W; x++) perp.push(H + x);
    else for (let y = 0; y < H; y++) perp.push(y);
    for (const starts of placements) {
      const child = g.slice();
      applyPlacement(child, best.isRow, best.idx, clue, starts);
      const ps = propagate(child, perp);
      if (ps === 'budget') return null;
      if (ps !== 'contradiction') survivors.push(child);
      if (spent > budget || work > WHOLE_SET_BUDGET) return null;
    }
    if (survivors.length === 0) return null;
    if (survivors.length === 1) return search(survivors[0]);
    // Intersect survivors: cells all agree on are forced in g.
    let forced = 0;
    const first = survivors[0];
    for (let i = 0; i < N; i++) {
      if (g[i] !== UNKNOWN) continue;
      const v = first[i];
      if (v === UNKNOWN) continue;
      let all = true;
      for (let s = 1; s < survivors.length; s++) {
        if (survivors[s][i] !== v) { all = false; break; }
      }
      if (all) { g[i] = v; forced++; }
    }
    if (forced > 0) return search(g);
    // No progress from probing: branch over the surviving completions,
    // fewest unknowns first (most constrained child first).
    const unkCounts = survivors.map((s) => {
      let u = 0;
      for (let i = 0; i < N; i++) if (s[i] === UNKNOWN) u++;
      return u;
    });
    const order = survivors.map((_, i) => i).sort((a, b) => unkCounts[a] - unkCounts[b]);
    for (const oi of order) {
      const r = search(survivors[oi]);
      if (r) return r;
      if (spent > budget || work > WHOLE_SET_BUDGET) return null;
    }
    return null;
  }

  // Root cell probing first: it cracks puzzles line solving leaves loose.
  const ps = probe(grid, PROBE_BUDGET);
  if (ps === 'solved') return grid;
  if (ps === 'contradiction') return grid;
  const solved = search(grid);
  return solved ?? grid;
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

for (const id of readdirSync(I).sort()) {
  const { width: W, height: H, rows, cols } = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(W, H, rows, cols, PER_PUZZLE_BUDGET);
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
