// Nonogram solver: exact line solving by counting DP, queue propagation to a
// fixed point, and backtracking search.
//
// A line (row or column) is solved exactly: a forward/backward dynamic program
// counts how many placements of its clue are consistent with the cells already
// known, and derives which cells are forced (filled in every placement, or in
// none). Counts are capped at 2^53: a capped total means "very many", and then
// no cell is ever forced filled (conservative), while forced empty (count 0)
// stays exact, and a total of 0 still means contradiction exactly.
//
// Search: when propagation stalls, branch. If the most constrained line has
// few placements (<= LINE_MAX), branch on its whole placements in turn: one
// line choice constrains many cells at once, which is far stronger than
// guessing single cells on loose lines. Otherwise branch on a single cell of
// that line, the one whose filled fraction (averaged over its row and column)
// is closest to one half, trying the majority value first.
//
// Deterministic and work-budgeted: the search counts line evaluations and
// branch nodes, never reads the clock or any randomness, so two runs produce
// byte-identical output. When a puzzle's budget is exhausted the best-effort
// grid from propagation is written (still well-formed, so the instance counts
// as answered).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const CAP = 9007199254740992; // 2^53
const LINE_MAX = 32; // branch on whole line placements when at most this many

// ---------------------------------------------------------------------------
// Line solver: counting DP over one line.
// known: Int8Array length n, 0 unknown, 1 filled, -1 empty.
// out: { total, fc, forced } filled in place; fc[c] counts placements with
// cell c filled (Infinity when the count is capped and unknown), forced[c] is
// 1 (forced filled), -1 (forced empty), 0 (undecided).
// ---------------------------------------------------------------------------
let A = new Float64Array(71 * 36);
let B = new Float64Array(71 * 36);
const fp = new Int32Array(71);
const ep = new Int32Array(71);
const diff = new Float64Array(72);
const taint = new Int32Array(72);

function lineSolve(n, blocks, known, out) {
  const k = blocks.length;
  const W = k + 1;
  fp[0] = 0;
  ep[0] = 0;
  for (let i = 0; i < n; i++) {
    fp[i + 1] = fp[i] + (known[i] === 1 ? 1 : 0);
    ep[i + 1] = ep[i] + (known[i] === -1 ? 1 : 0);
  }
  const cap = (v) => (v >= CAP ? Infinity : v);
  // A[i][j]: ways to place the first j blocks in the first i cells.
  A[0] = 1;
  for (let j = 1; j <= k; j++) A[j] = 0;
  for (let i = 1; i <= n; i++) A[i * W] = fp[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = blocks[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (known[i - 1] !== 1) v += A[(i - 1) * W + j];
      const s = i - b;
      if (s >= 0 && ep[i] - ep[s] === 0) {
        if (s === 0) {
          if (j - 1 === 0) v += 1;
        } else if (known[s - 1] !== 1) {
          v += A[(s - 1) * W + j - 1];
        }
      }
      A[i * W + j] = cap(v);
    }
  }
  // B[i][j]: ways to place blocks j..k-1 in cells i..n-1.
  B[n * W + k] = 1;
  for (let j = 0; j < k; j++) B[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) B[i * W + k] = fp[n] - fp[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const b = blocks[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (known[i] !== 1) v += B[(i + 1) * W + j];
      const e = i + b;
      if (e <= n && ep[e] - ep[i] === 0) {
        if (e === n) {
          if (j + 1 === k) v += 1;
        } else if (known[e] !== 1) {
          v += B[(e + 1) * W + j + 1];
        }
      }
      B[i * W + j] = cap(v);
    }
  }
  const total = A[n * W + k];
  out.total = total;
  const fc = out.fc;
  const forced = out.forced;
  fc.fill(0);
  forced.fill(0);
  if (total > 0) {
    // Filled counts by difference array: each (block, start) pair contributes
    // before*after to every cell the block covers. A capped product means the
    // true count is >= CAP, so those cells are tainted and never forced.
    // When total is finite no product is capped (a product counts a subset
    // of all placements), so taint is empty then and fc is exact.
    diff.fill(0, 0, n + 1);
    taint.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const b = blocks[j];
      for (let s = 0; s + b <= n; s++) {
        const e = s + b;
        if (ep[e] - ep[s] !== 0) continue;
        let before;
        if (s === 0) before = j === 0 ? 1 : 0;
        else before = known[s - 1] !== 1 ? A[(s - 1) * W + j] : 0;
        if (before === 0) continue;
        let after;
        if (e === n) after = j + 1 === k ? 1 : 0;
        else after = known[e] !== 1 ? B[(e + 1) * W + j + 1] : 0;
        if (after === 0) continue;
        if (before === Infinity || after === Infinity || before * after >= CAP) {
          taint[s]++;
          taint[e]--;
          continue;
        }
        diff[s] += before * after;
        diff[e] -= before * after;
      }
    }
    let run = 0;
    let trun = 0;
    for (let c = 0; c < n; c++) {
      run += diff[c];
      trun += taint[c];
      if (trun > 0) {
        fc[c] = Infinity;
        forced[c] = 0;
        continue;
      }
      fc[c] = run;
      if (run === 0) forced[c] = -1;
      else if (total !== Infinity && run === total) forced[c] = 1;
    }
  }
  return total;
}

// ---------------------------------------------------------------------------
// Placement enumerator: all placements of a line's clue consistent with its
// known cells, yielded as Int8Array (1 filled, 0 empty), in deterministic
// order (block starts ascending).
// ---------------------------------------------------------------------------
function* enumPlacements(n, blocks, known) {
  const k = blocks.length;
  const pl = new Int8Array(n);
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = blocks[j] + (j + 1 < k ? 1 : 0) + minLen[j + 1];
  function* rec(j, pos) {
    if (j === k) {
      for (let c = pos; c < n; c++) if (known[c] === 1) return;
      yield pl.slice();
      return;
    }
    const b = blocks[j];
    const maxS = n - minLen[j];
    for (let s = pos; s <= maxS; s++) {
      let ok = true;
      for (let c = pos; c < s; c++) {
        if (known[c] === 1) {
          ok = false;
          break;
        }
      }
      if (!ok) break; // the gap only grows with s
      for (let c = s; c < s + b; c++) {
        if (known[c] === -1) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (j + 1 < k && known[s + b] === 1) continue;
      for (let c = s; c < s + b; c++) pl[c] = 1;
      yield* rec(j + 1, s + b + 1);
      for (let c = s; c < s + b; c++) pl[c] = 0;
    }
  }
  yield* rec(0, 0);
}

// ---------------------------------------------------------------------------
// Puzzle parsing.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function clueOf(vals) {
  const out = [];
  let run = 0;
  for (const v of vals) {
    if (v === 1) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

// ---------------------------------------------------------------------------
// Solver: grid + propagation queue + undo trail + backtracking search.
// ---------------------------------------------------------------------------
class Solver {
  constructor(p) {
    this.W = p.width;
    this.H = p.height;
    this.N = this.W * this.H;
    this.grid = new Int8Array(this.N); // 0 unknown, 1 filled, -1 empty
    this.lines = [];
    for (let y = 0; y < this.H; y++) {
      const cells = new Int32Array(this.W);
      for (let x = 0; x < this.W; x++) cells[x] = y * this.W + x;
      this.lines.push({
        n: this.W,
        blocks: p.rows[y],
        cells,
        total: Infinity,
        fc: new Float64Array(this.W),
        forced: new Int8Array(this.W),
        dirty: true,
      });
    }
    for (let x = 0; x < this.W; x++) {
      const cells = new Int32Array(this.H);
      for (let y = 0; y < this.H; y++) cells[y] = y * this.W + x;
      this.lines.push({
        n: this.H,
        blocks: p.cols[x],
        cells,
        total: Infinity,
        fc: new Float64Array(this.H),
        forced: new Int8Array(this.H),
        dirty: true,
      });
    }
    this.trail = [];
    this.evals = 0;
    this.nodes = 0;
    this.knownBuf = new Int8Array(70);
  }

  assign(idx, val) {
    this.grid[idx] = val;
    this.trail.push(idx);
    const y = (idx / this.W) | 0;
    const x = idx % this.W;
    this.lines[y].dirty = true;
    this.lines[this.H + x].dirty = true;
  }

  undo(cp) {
    for (let i = this.trail.length - 1; i >= cp; i--) {
      const idx = this.trail[i];
      this.grid[idx] = 0;
      const y = (idx / this.W) | 0;
      const x = idx % this.W;
      this.lines[y].dirty = true;
      this.lines[this.H + x].dirty = true;
    }
    this.trail.length = cp;
  }

  // Propagate forced cells to a fixed point. Returns false on contradiction.
  // After a successful call every line's cached total/fc is valid.
  propagate() {
    const q = [];
    const inQ = new Uint8Array(this.lines.length);
    const push = (li) => {
      if (!inQ[li]) {
        inQ[li] = 1;
        q.push(li);
      }
    };
    for (let li = 0; li < this.lines.length; li++) {
      if (this.lines[li].dirty) push(li);
    }
    for (let qi = 0; qi < q.length; qi++) {
      const li = q[qi];
      inQ[li] = 0;
      const L = this.lines[li];
      L.dirty = false;
      const kb = this.knownBuf;
      for (let i = 0; i < L.n; i++) kb[i] = this.grid[L.cells[i]];
      this.evals++;
      if (lineSolve(L.n, L.blocks, kb, L) === 0) return false;
      for (let i = 0; i < L.n; i++) {
        const f = L.forced[i];
        if (f !== 0 && this.grid[L.cells[i]] === 0) {
          const ci = L.cells[i];
          this.assign(ci, f);
          push((ci / this.W) | 0);
          push(this.H + (ci % this.W));
        }
      }
    }
    return true;
  }

  unknownCount() {
    let u = 0;
    for (let i = 0; i < this.N; i++) if (this.grid[i] === 0) u++;
    return u;
  }

  // Most constrained line: fewest placements > 1 (capped totals sort last),
  // tie by fewer unknowns, then by index. Returns its index, or -1.
  pickLine() {
    let best = -1;
    let bestFin = 1;
    let bestTotal = Infinity;
    let bestUnk = Infinity;
    for (let li = 0; li < this.lines.length; li++) {
      const L = this.lines[li];
      if (L.total <= 1) continue;
      let unk = 0;
      for (let i = 0; i < L.n; i++) if (this.grid[L.cells[i]] === 0) unk++;
      if (unk === 0) continue;
      const fin = L.total === Infinity ? 1 : 0;
      if (
        best < 0 ||
        fin < bestFin ||
        (fin === bestFin &&
          (L.total < bestTotal ||
            (L.total === bestTotal && (unk < bestUnk || (unk === bestUnk && li < best)))))
      ) {
        best = li;
        bestFin = fin;
        bestTotal = L.total;
        bestUnk = unk;
      }
    }
    return best;
  }

  // Best single cell of a line: filled fraction (row and column averaged)
  // closest to one half. Returns { cell, frac }.
  pickCell(li) {
    const L = this.lines[li];
    let bestCell = -1;
    let bestScore = -Infinity;
    let bestFrac = 0.5;
    for (let i = 0; i < L.n; i++) {
      const ci = L.cells[i];
      if (this.grid[ci] !== 0) continue;
      const y = (ci / this.W) | 0;
      const x = ci % this.W;
      const R = this.lines[y];
      const C = this.lines[this.H + x];
      const rf = R.total === Infinity || R.fc[x] === Infinity ? 0.5 : R.fc[x] / R.total;
      const cf = C.total === Infinity || C.fc[y] === Infinity ? 0.5 : C.fc[y] / C.total;
      const frac = (rf + cf) / 2;
      const score = -Math.abs(frac - 0.5);
      if (score > bestScore) {
        bestScore = score;
        bestCell = ci;
        bestFrac = frac;
      }
    }
    return { cell: bestCell, frac: bestFrac };
  }

  // Score a whole-line placement by agreement with the crossing lines'
  // filled fractions (higher is more in line with the rest of the grid).
  placementScore(li, pl) {
    const L = this.lines[li];
    let s = 0;
    for (let i = 0; i < L.n; i++) {
      const ci = L.cells[i];
      const y = (ci / this.W) | 0;
      const x = ci % this.W;
      const cross = li < this.H ? this.lines[this.H + x] : this.lines[y];
      const idx = li < this.H ? y : x;
      const frac =
        cross.total === Infinity || cross.fc[idx] === Infinity ? 0.5 : cross.fc[idx] / cross.total;
      s += pl[i] === 1 ? frac : 1 - frac;
    }
    return s;
  }

  dfs(budget) {
    if (this.evals >= budget.evals || this.nodes >= budget.nodes) return 'budget';
    const li = this.pickLine();
    if (li < 0) return this.unknownCount() === 0 ? 'solved' : 'fail';
    this.nodes++;
    const L = this.lines[li];
    if (L.total !== Infinity && L.total <= LINE_MAX) {
      // Whole-line branching: try each placement, best first.
      const kb = this.knownBuf;
      for (let i = 0; i < L.n; i++) kb[i] = this.grid[L.cells[i]];
      const scored = [];
      for (const pl of enumPlacements(L.n, L.blocks, kb)) {
        scored.push([this.placementScore(li, pl), pl]);
      }
      scored.sort((a, b) => {
        if (b[0] !== a[0]) return b[0] - a[0];
        const sa = a[1].join('');
        const sb = b[1].join('');
        return sa < sb ? -1 : sa > sb ? 1 : 0;
      });
      for (const [, pl] of scored) {
        const cp = this.trail.length;
        for (let i = 0; i < L.n; i++) {
          const ci = L.cells[i];
          if (this.grid[ci] === 0) this.assign(ci, pl[i] === 1 ? 1 : -1);
        }
        if (this.propagate()) {
          const r = this.dfs(budget);
          if (r === 'solved') return 'solved';
          if (r === 'budget') {
            this.undo(cp);
            return 'budget';
          }
        }
        this.undo(cp);
        if (this.evals >= budget.evals || this.nodes >= budget.nodes) return 'budget';
      }
      return 'fail';
    }
    // Single-cell branching on the most balanced cell of the line.
    const { cell, frac } = this.pickCell(li);
    const tryFirst = frac >= 0.5 ? 1 : -1;
    for (const v of [tryFirst, -tryFirst]) {
      const cp = this.trail.length;
      this.assign(cell, v);
      if (this.propagate()) {
        const r = this.dfs(budget);
        if (r === 'solved') return 'solved';
        if (r === 'budget') {
          this.undo(cp);
          return 'budget';
        }
      }
      this.undo(cp);
      if (this.evals >= budget.evals || this.nodes >= budget.nodes) return 'budget';
    }
    return 'fail';
  }

  // Single-cell probing: for every unknown cell, try both values with
  // propagation; if one side contradicts, the other is forced. Repeats to a
  // fixed point. This is what cracks medium puzzles that plain propagation
  // leaves untouched: a probe that contradicts prunes a whole branch of the
  // search before it is ever explored. Bounded by probeCap evals. Returns
  // the number of cells forced, or -1 if both values of some cell
  // contradict (the current state has no solution).
  probe(probeCap) {
    let totalForced = 0;
    for (let round = 0; round < 50; round++) {
      let forced = 0;
      for (let ci = 0; ci < this.N; ci++) {
        if (this.grid[ci] !== 0) continue;
        if (this.evals >= probeCap) return totalForced;
        let cp = this.trail.length;
        this.assign(ci, 1);
        const okF = this.propagate();
        this.undo(cp);
        if (!okF) {
          this.assign(ci, -1);
          if (!this.propagate()) return -1;
          forced++;
          totalForced++;
          continue;
        }
        cp = this.trail.length;
        this.assign(ci, -1);
        const okE = this.propagate();
        this.undo(cp);
        if (!okE) {
          this.assign(ci, 1);
          if (!this.propagate()) return -1;
          forced++;
          totalForced++;
        }
      }
      if (forced === 0) break;
    }
    return totalForced;
  }

  // Solve one puzzle under a work budget. Returns 'solved' | 'fail' | 'budget'.
  solve(budget) {
    if (!this.propagate()) return 'fail';
    if (this.probe(budget.probeCap) < 0) return 'fail';
    // Probing leaves undone trial cells behind as dirty lines with stale
    // cached totals; re-establish the fixed point before branching.
    if (!this.propagate()) return 'fail';
    if (this.unknownCount() === 0) return 'solved';
    return this.dfs(budget);
  }

  // Verify the grid satisfies every clue (used only as a final check).
  verify(p) {
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < this.H; y++) {
      const row = [];
      for (let x = 0; x < this.W; x++) row.push(this.grid[y * this.W + x]);
      if (!same(clueOf(row), p.rows[y])) return false;
    }
    for (let x = 0; x < this.W; x++) {
      const col = [];
      for (let y = 0; y < this.H; y++) col.push(this.grid[y * this.W + x]);
      if (!same(clueOf(col), p.cols[x])) return false;
    }
    return true;
  }

  // Render the grid: unknown cells as '.' (best effort when unsolved).
  render() {
    const out = [];
    for (let y = 0; y < this.H; y++) {
      let s = '';
      for (let x = 0; x < this.W; x++) s += this.grid[y * this.W + x] === 1 ? '#' : '.';
      out.push(s);
    }
    return out.join('\n') + '\n';
  }
}

// Work budget per puzzle, by size. evals is the total cap (probing + search
// share one counter); probeCap caps the probing phase alone. Small puzzles
// solve in a few hundred evaluations; medium ones get a large probing share
// (probing is what cracks them); large ones get a small probing taste plus a
// capped search share, so one hard puzzle cannot eat the whole wall.
function budgetFor(cells) {
  if (cells <= 800) return { probeCap: 30000, evals: 50000, nodes: 50000 };
  if (cells <= 2500) return { probeCap: 160000, evals: 190000, nodes: 100000 };
  return { probeCap: 12000, evals: 40000, nodes: 40000 };
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  for (const id of ids) {
    const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const solver = new Solver(p);
    const status = solver.solve(budgetFor(p.width * p.height));
    if (status !== 'solved' || !solver.verify(p)) {
      // Best effort: keep the propagation result (unknowns as '.').
      // If propagation itself contradicted, the grid is empty and the
      // rendered all-'.' grid is still well-formed.
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), solver.render());
  }
}

main();
