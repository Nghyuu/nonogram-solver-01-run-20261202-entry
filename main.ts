// Nonogram solver, written from scratch.
//
// Approach:
//  1. Line solver: for one row/column, a forward/backward dynamic program
//     over (cells used, blocks placed) finds exactly which cells are filled
//     in every placement consistent with the known cells, and which are
//     empty in every such placement. Cells forced either way are fixed.
//  2. Propagation: rows and columns are re-solved from a queue until no
//     line changes any more.
//  3. Probing: cells in the lines with the fewest consistent placements are
//     tried both ways (with propagation); a contradiction forces the other
//     value. Repeated until a full pass changes nothing.
//  4. Backtracking: branch on a whole consistent placement of the line
//     with the fewest consistent placements (a full row or column fixed at
//     once, which is what makes the crossing lines bite when single cells
//     do not). If that line has too many placements, fall back to branching
//     on its highest-confidence unknown cell, likelier value first.
//  5. All budgets are counted in work (line-solver calls and search nodes),
//     never in wall-clock time, so two runs are byte-identical.
//
// Input:  $MAKEFUN_INPUT_DIR (else /input) holding i001..i010/puzzle.txt
// Output: $MAKEFUN_OUTPUT_DIR (else /output) holding i001..i010/solution.txt
// Node 22, standard library only, no dependencies.

import * as fs from 'node:fs';
import * as path from 'node:path';

// ---------------------------------------------------------------------------
// Deterministic work budgets (counts, never the clock).
// ---------------------------------------------------------------------------
const CAP = 1000000000; // placement counts are capped; they are only heuristics
let work = 0; // line-solver / counting calls across the whole set
const WORK_LIMIT = 650000; // global backstop across the whole set (keeps the run well inside 60 s even on a slower grader)
const PER_PUZZLE_WORK_HIGH = 150000; // per-puzzle cap when probing resolves most of the puzzle (looks tractable)
const PER_PUZZLE_WORK_LOW = 50000; // per-puzzle cap when the puzzle looks intractable: do not burn the run on it
const PROBE_MIN_PLACEMENTS = 50000; // skip probing entirely when every line has more consistent placements than this: a single wrong cell then almost never contradicts, so probing burns passes for nothing
const NODE_LIMIT = 30000; // backtracking nodes per puzzle
const PROBE_PASS_CAP = 30; // probing passes per puzzle (work budget caps it)
const PLACEMENT_LIMIT = 256; // branch on a whole line placement only if it has at most this many
let workExhausted = false;
let puzzleWork0 = 0; // work counter at the start of the current puzzle
let puzzleWorkLimit = PER_PUZZLE_WORK_LOW; // cap for the current puzzle, set after probing

class BudgetOut extends Error {
  constructor() {
    super('work budget exhausted');
  }
}

function spendWork() {
  work += 1;
  if (work > WORK_LIMIT) {
    workExhausted = true;
    throw new BudgetOut();
  }
  if (work - puzzleWork0 > puzzleWorkLimit) {
    throw new BudgetOut();
  }
}

// ---------------------------------------------------------------------------
// Reusable scratch buffers for the line DP tables.
// ---------------------------------------------------------------------------
let SCR = null;
function scratchFor(n, k) {
  if (!SCR || SCR.n < n || SCR.k < k) {
    const N = Math.max(n, SCR ? SCR.n : 0);
    const K = Math.max(k, SCR ? SCR.k : 0);
    SCR = {
      n: N,
      k: K,
      F: new Uint8Array((N + 1) * (K + 1)),
      S: new Uint8Array((N + 1) * (K + 1)),
      FC: new Float64Array((N + 1) * (K + 1)),
      SCt: new Float64Array((N + 1) * (K + 1)),
      prefE: new Int32Array(N + 1),
      prefF: new Int32Array(N + 1),
      forced: new Int8Array(N),
    };
  }
  return SCR;
}

// Fill prefix sums of known-empty / known-filled cells for a line.
function buildPrefixes(sc, line, n) {
  const prefE = sc.prefE;
  const prefF = sc.prefF;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === 0 ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === 1 ? 1 : 0);
  }
}

// ---------------------------------------------------------------------------
// Line solver.
//
// line: Int8Array of length n, values -1 unknown / 0 empty / 1 filled.
// clue: array of block lengths (empty array = no filled cells).
// Returns null on contradiction, else an Int8Array of length n where entry
// i is 0/1 when an unknown cell is forced to that value, -1 otherwise.
// ---------------------------------------------------------------------------
function solveLine(line, clue) {
  const n = line.length;
  const k = clue.length;
  const sc = scratchFor(n, k);
  const stride = k + 1;
  const F = sc.F;
  const S = sc.S;
  spendWork();
  buildPrefixes(sc, line, n);
  const prefE = sc.prefE;
  const prefF = sc.prefF;
  const noFilled = (a, b) => prefF[b] - prefF[a] === 0;
  const blockOk = (s, len) => prefE[s + len] - prefE[s] === 0;

  // F[i][j]: first j blocks fit inside cells [0, i).
  for (let i = 0; i <= n; i++) F[i * stride] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && line[i - 1] !== 1 && F[(i - 1) * stride + j]) v = 1;
      if (!v && i >= len && blockOk(i - len, len)) {
        const s = i - len;
        if (s === 0) {
          if (F[j - 1]) v = 1;
        } else if (line[s - 1] !== 1 && F[(s - 1) * stride + j - 1]) {
          v = 1;
        }
      }
      F[i * stride + j] = v;
    }
  }
  if (!F[n * stride + k]) return null; // no consistent placement at all

  // S[i][j]: blocks j..k-1 fit inside cells [i, n).
  for (let i = 0; i <= n; i++) S[i * stride + k] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && line[i] !== 1 && S[(i + 1) * stride + j]) v = 1;
      if (!v && i + len <= n && blockOk(i, len)) {
        const e = i + len;
        if (e === n) {
          if (S[n * stride + j + 1]) v = 1;
        } else if (line[e] !== 1 && S[(e + 1) * stride + j + 1]) {
          v = 1;
        }
      }
      S[i * stride + j] = v;
    }
  }

  // Which cells can be filled in some full placement?
  const canFill = new Uint8Array(n);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!blockOk(s, len)) continue;
      let pre;
      if (s === 0) pre = F[j];
      else pre = line[s - 1] !== 1 && F[(s - 1) * stride + j] ? 1 : 0;
      if (!pre) continue;
      const e = s + len;
      let suf;
      if (j === k - 1) suf = S[e * stride + k];
      else suf = e < n && line[e] !== 1 && S[(e + 1) * stride + j + 1] ? 1 : 0;
      if (!suf) continue;
      for (let c = s; c < e; c++) canFill[c] = 1;
    }
  }

  // Which cells can be empty in some full placement?
  const forced = sc.forced;
  for (let c = 0; c < n; c++) forced[c] = -1;
  for (let c = 0; c < n; c++) {
    if (line[c] !== -1) continue;
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (F[c * stride + j] && S[(c + 1) * stride + j]) {
        canEmpty = 1;
        break;
      }
    }
    if (!canFill[c] && !canEmpty) return null; // inconsistent known cells
    if (!canFill[c]) forced[c] = 0;
    else if (!canEmpty) forced[c] = 1;
  }
  return forced.subarray(0, n);
}

// ---------------------------------------------------------------------------
// Placement counting (same DP, but counting placements, capped at CAP).
// countTotal returns the number of consistent placements (0 = contradiction).
// countLineFull additionally returns per-cell filled/empty placement counts.
// ---------------------------------------------------------------------------
function countTotal(line, clue) {
  const n = line.length;
  const k = clue.length;
  const sc = scratchFor(n, k);
  const stride = k + 1;
  const FC = sc.FC;
  spendWork();
  buildPrefixes(sc, line, n);
  const prefE = sc.prefE;
  const prefF = sc.prefF;
  for (let i = 0; i <= n; i++) FC[i * stride] = prefF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && line[i - 1] !== 1) v = FC[(i - 1) * stride + j];
      if (i >= len && prefE[i] - prefE[i - len] === 0) {
        const s = i - len;
        let add = 0;
        if (s === 0) add = FC[j - 1];
        else if (line[s - 1] !== 1) add = FC[(s - 1) * stride + j - 1];
        v = Math.min(CAP, v + add);
      }
      FC[i * stride + j] = v;
    }
  }
  return FC[n * stride + k];
}

function countLineFull(line, clue) {
  const n = line.length;
  const k = clue.length;
  const sc = scratchFor(n, k);
  const stride = k + 1;
  const FC = sc.FC;
  const SCt = sc.SCt;
  spendWork();
  buildPrefixes(sc, line, n);
  const prefE = sc.prefE;
  const prefF = sc.prefF;
  for (let i = 0; i <= n; i++) FC[i * stride] = prefF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && line[i - 1] !== 1) v = FC[(i - 1) * stride + j];
      if (i >= len && prefE[i] - prefE[i - len] === 0) {
        const s = i - len;
        let add = 0;
        if (s === 0) add = FC[j - 1];
        else if (line[s - 1] !== 1) add = FC[(s - 1) * stride + j - 1];
        v = Math.min(CAP, v + add);
      }
      FC[i * stride + j] = v;
    }
  }
  const total = FC[n * stride + k];
  if (total === 0) return null;
  for (let i = 0; i <= n; i++) {
    SCt[i * stride + k] = prefF[n] - prefF[i] === 0 ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && line[i] !== 1) v = SCt[(i + 1) * stride + j];
      if (i + len <= n && prefE[i + len] - prefE[i] === 0) {
        const e = i + len;
        let add = 0;
        if (e === n) add = SCt[n * stride + j + 1];
        else if (line[e] !== 1) add = SCt[(e + 1) * stride + j + 1];
        v = Math.min(CAP, v + add);
      }
      SCt[i * stride + j] = v;
    }
  }
  const fillWays = new Float64Array(n);
  const emptyWays = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    if (line[c] === 1) {
      fillWays[c] = total;
      emptyWays[c] = 0;
      continue;
    }
    if (line[c] === 0) {
      fillWays[c] = 0;
      emptyWays[c] = total;
      continue;
    }
    let fw = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const sMin = Math.max(0, c - len + 1);
      const sMax = Math.min(c, n - len);
      for (let s = sMin; s <= sMax; s++) {
        if (prefE[s + len] - prefE[s] > 0) continue;
        let pre = 0;
        if (s === 0) pre = FC[j];
        else if (line[s - 1] !== 1) pre = FC[(s - 1) * stride + j];
        if (!pre) continue;
        const e = s + len;
        let suf = 0;
        if (j === k - 1) suf = SCt[e * stride + k];
        else if (e < n && line[e] !== 1) suf = SCt[(e + 1) * stride + j + 1];
        if (!suf) continue;
        fw = Math.min(CAP, fw + Math.min(CAP, pre * suf));
      }
    }
    fillWays[c] = fw;
    let ew = 0;
    for (let j = 0; j <= k; j++) {
      ew = Math.min(CAP, ew + Math.min(CAP, FC[c * stride + j] * SCt[(c + 1) * stride + j]));
    }
    emptyWays[c] = ew;
  }
  return { total, fillWays, emptyWays };
}

// ---------------------------------------------------------------------------
// Grid helpers. Grid is a flat Int8Array, index y * W + x, -1/0/1.
// ---------------------------------------------------------------------------
function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) n++;
  return n;
}

function lineMatches(grid, start, step, len, clue) {
  const runs = [];
  let cur = 0;
  for (let i = 0; i < len; i++) {
    if (grid[start + i * step] === 1) cur++;
    else if (cur > 0) {
      runs.push(cur);
      cur = 0;
    }
  }
  if (cur > 0) runs.push(cur);
  if (runs.length !== clue.length) return false;
  for (let i = 0; i < runs.length; i++) if (runs[i] !== clue[i]) return false;
  return true;
}

function verifyGrid(grid, W, H, rowClues, colClues) {
  for (let y = 0; y < H; y++) {
    if (!lineMatches(grid, y * W, 1, W, rowClues[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!lineMatches(grid, x, W, H, colClues[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation: queue rows and columns, re-solve each dirty line until fixed.
// Returns 1 on success, 0 on contradiction. Mutates grid.
// With seedRow/seedCol given (>= 0), only that row and column start dirty:
// a single changed cell can only affect its own row and column first, and
// the cascade follows from there. Without a seed, every line starts dirty.
// Lines with no unknown cells are skipped: they cannot change.
function propagate(grid, W, H, rowClues, colClues, seedRow, seedCol, maxSolves) {
  if (maxSolves === undefined) maxSolves = Infinity;
  let solves = 0;
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  const rowQ = [];
  const colQ = [];
  if (seedRow === undefined || seedRow === -2) {
    for (let y = 0; y < H; y++) {
      rowDirty[y] = 1;
      rowQ.push(y);
    }
  } else if (seedRow >= 0) {
    rowDirty[seedRow] = 1;
    rowQ.push(seedRow);
  }
  if (seedCol === undefined || seedCol === -2) {
    for (let x = 0; x < W; x++) {
      colDirty[x] = 1;
      colQ.push(x);
    }
  } else if (seedCol >= 0) {
    colDirty[seedCol] = 1;
    colQ.push(seedCol);
  }
  let rh = 0;
  let ch = 0;
  const lineBuf = new Int8Array(Math.max(W, H));
  while (rh < rowQ.length || ch < colQ.length) {
    while (rh < rowQ.length) {
      const y = rowQ[rh++];
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let hasUnknown = false;
      for (let x = 0; x < W; x++) {
        lineBuf[x] = grid[y * W + x];
        if (lineBuf[x] === -1) hasUnknown = true;
      }
      if (!hasUnknown) continue;
      if (solves >= maxSolves) return 1;
      solves++;
      const res = solveLine(lineBuf.subarray(0, W), rowClues[y]);
      if (res === null) return 0;
      for (let x = 0; x < W; x++) {
        if (res[x] !== -1) {
          grid[y * W + x] = res[x];
          if (!colDirty[x]) {
            colDirty[x] = 1;
            colQ.push(x);
          }
        }
      }
    }
    while (ch < colQ.length) {
      const x = colQ[ch++];
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let hasUnknown = false;
      for (let y = 0; y < H; y++) {
        lineBuf[y] = grid[y * W + x];
        if (lineBuf[y] === -1) hasUnknown = true;
      }
      if (!hasUnknown) continue;
      if (solves >= maxSolves) return 1;
      solves++;
      const res = solveLine(lineBuf.subarray(0, H), colClues[x]);
      if (res === null) return 0;
      for (let y = 0; y < H; y++) {
        if (res[y] !== -1) {
          grid[y * W + x] = res[y];
          if (!rowDirty[y]) {
            rowDirty[y] = 1;
            rowQ.push(y);
          }
        }
      }
    }
  }
  return 1;
}

// ---------------------------------------------------------------------------
// Probing: try every unknown cell both ways (row-major order).
// Returns 0 on contradiction, 1 if anything was forced, 2 if no progress.
// Each trial propagates only from the tried cell, so a trial is a small
// cascade, not a full re-solve.
function probePass(grid, W, H, rowClues, colClues) {
  let changed = false;
  for (let i = 0; i < W * H; i++) {
    if (grid[i] !== -1) continue;
    const cy = Math.floor(i / W);
    const cx = i - cy * W;
    let trial = grid.slice();
    trial[i] = 1;
    if (propagate(trial, W, H, rowClues, colClues, cy, cx) === 0) {
      grid[i] = 0;
      changed = true;
      if (propagate(grid, W, H, rowClues, colClues, cy, cx) === 0) return 0;
      continue;
    }
    trial = grid.slice();
    trial[i] = 0;
    if (propagate(trial, W, H, rowClues, colClues, cy, cx) === 0) {
      grid[i] = 1;
      changed = true;
      if (propagate(grid, W, H, rowClues, colClues, cy, cx) === 0) return 0;
    }
  }
  return changed ? 1 : 2;
}

// Enumerate every placement of a line consistent with its known cells,
// up to limit placements. Returns null when there are more than limit,
// an empty array when there are none (contradiction), else the placements
// (each an Int8Array of 0/1, in deterministic left-to-right order).
function enumeratePlacements(line, clue, limit) {
  const n = line.length;
  const k = clue.length;
  const sc = scratchFor(n, k);
  const stride = k + 1;
  const S = sc.S;
  spendWork();
  buildPrefixes(sc, line, n);
  const prefE = sc.prefE;
  const prefF = sc.prefF;
  // S[i][j]: blocks j..k-1 fit inside cells [i, n).
  for (let i = 0; i <= n; i++) S[i * stride + k] = prefF[n] - prefF[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && line[i] !== 1 && S[(i + 1) * stride + j]) v = 1;
      if (!v && i + len <= n && prefE[i + len] - prefE[i] === 0) {
        const e = i + len;
        if (e === n) {
          if (S[n * stride + j + 1]) v = 1;
        } else if (line[e] !== 1 && S[(e + 1) * stride + j + 1]) {
          v = 1;
        }
      }
      S[i * stride + j] = v;
    }
  }
  if (!S[0]) return [];
  const placements = [];
  const cur = new Int8Array(n);
  function rec(j, pos) {
    if (placements.length > limit) return;
    if (j === k) {
      // cells from pos on must hold no known-filled cell; pos can be n+1
      // when the last block ends at the line end, in which case there is
      // nothing left to check
      if (pos <= n && prefF[n] - prefF[pos] > 0) return;
      placements.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let st = pos; st + len <= n; st++) {
      // the gap [pos, st) must hold no known-filled cell; it only grows
      if (prefF[st] - prefF[pos] > 0) break;
      if (prefE[st + len] - prefE[st] > 0) continue;
      const e = st + len;
      // the cell right after the block must be empty (separator, or the
      // tail after the last block); a known-filled cell there kills it
      if (e < n && line[e] === 1) continue;
      let ok;
      if (j === k - 1) ok = S[e * stride + k] === 1;
      else ok = e < n && S[(e + 1) * stride + j + 1] === 1;
      if (!ok) continue;
      for (let c = st; c < e; c++) cur[c] = 1;
      rec(j + 1, e + 1);
      for (let c = st; c < e; c++) cur[c] = 0;
      if (placements.length > limit) return;
    }
  }
  rec(0, 0);
  return placements.length > limit ? null : placements;
}

// ---------------------------------------------------------------------------
// Backtracking search. Grid must already be propagated.
// Returns a solved grid or null.
// Branch line: among the lines with the fewest unknown cells, the one with
// the fewest consistent placements. If it has few placements, branch on a
// whole placement of it; otherwise branch on its highest-confidence
// unknown cell, likelier value first.
function search(grid, W, H, rowClues, colClues, state) {
  const lineBuf = new Int8Array(Math.max(W, H));
  const cands = [];
  let totUnknown = 0;
  for (let y = 0; y < H; y++) {
    let u = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === -1) u++;
    totUnknown += u;
    if (u > 0) cands.push({ kind: 0, idx: y, unknown: u });
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === -1) u++;
    if (u > 0) cands.push({ kind: 1, idx: x, unknown: u });
  }
  if (cands.length === 0) return grid; // no unknown cells left: solved
  cands.sort((a, b) => a.unknown - b.unknown || a.kind - b.kind || a.idx - b.idx);
  let best = null;
  const nCand = Math.min(6, cands.length);
  for (let i = 0; i < nCand; i++) {
    const c = cands[i];
    let line;
    let clue;
    if (c.kind === 0) {
      for (let x = 0; x < W; x++) lineBuf[x] = grid[c.idx * W + x];
      line = lineBuf.subarray(0, W);
      clue = rowClues[c.idx];
    } else {
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + c.idx];
      line = lineBuf.subarray(0, H);
      clue = colClues[c.idx];
    }
    const total = countTotal(line, clue);
    if (total === 0) return null;
    if (!best || total < best.total) best = { kind: c.kind, idx: c.idx, total };
  }
  let line;
  let clue;
  if (best.kind === 0) {
    for (let x = 0; x < W; x++) lineBuf[x] = grid[best.idx * W + x];
    line = lineBuf.subarray(0, W);
    clue = rowClues[best.idx];
  } else {
    for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + best.idx];
    line = lineBuf.subarray(0, H);
    clue = colClues[best.idx];
  }

  if (best.total <= PLACEMENT_LIMIT) {
    const placements = enumeratePlacements(line, clue, PLACEMENT_LIMIT);
    if (placements !== null) {
      if (placements.length === 0) return null;
      for (const p of placements) {
        state.nodes += 1;
        if (state.nodes > NODE_LIMIT) throw new BudgetOut();
        const g = grid.slice();
        if (best.kind === 0) {
          for (let x = 0; x < W; x++) g[best.idx * W + x] = p[x];
        } else {
          for (let y = 0; y < H; y++) g[y * W + best.idx] = p[y];
        }
        const ok =
          best.kind === 0
            ? propagate(g, W, H, rowClues, colClues, best.idx, -2, totUnknown < 400 ? Infinity : 16)
            : propagate(g, W, H, rowClues, colClues, -2, best.idx, totUnknown < 400 ? Infinity : 16);
        if (ok === 0) continue;
        const r = search(g, W, H, rowClues, colClues, state);
        if (r) return r;
      }
      return null;
    }
    // too many placements after all: fall through to cell branching
  }

  const cnt = countLineFull(line, clue);
  if (cnt === null) return null;
  // Highest-confidence unknown cell: the one whose likelier value holds
  // the largest share of this line's placements. Trying that value first
  // makes the first descent mostly right, which is what finds a solution
  // fast on a satisfiable puzzle.
  let bestCell = -1;
  let bestConf = -1;
  let bestFill = 0;
  let bestEmpty = 0;
  for (let c = 0; c < line.length; c++) {
    if (line[c] !== -1) continue;
    const f = cnt.fillWays[c];
    const e = cnt.emptyWays[c];
    const conf = Math.max(f, e) / cnt.total;
    if (conf > bestConf) {
      bestConf = conf;
      bestCell = c;
      bestFill = f;
      bestEmpty = e;
    }
  }
  if (bestCell === -1) return grid;
  const order = bestFill >= bestEmpty ? [1, 0] : [0, 1];
  for (const v of order) {
    state.nodes += 1;
    if (state.nodes > NODE_LIMIT) throw new BudgetOut();
    const g = grid.slice();
    let sy;
    let sx;
    if (best.kind === 0) {
      g[best.idx * W + bestCell] = v;
      sy = best.idx;
      sx = bestCell;
    } else {
      g[bestCell * W + best.idx] = v;
      sy = bestCell;
      sx = best.idx;
    }
    if (propagate(g, W, H, rowClues, colClues, sy, sx, totUnknown < 400 ? Infinity : 16) === 0) continue;
    const r = search(g, W, H, rowClues, colClues, state);
    if (r) return r;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Always returns a grid (unknowns render as '.').
// ---------------------------------------------------------------------------
function solvePuzzle(W, H, rowClues, colClues) {
  const grid = new Int8Array(W * H).fill(-1);
  puzzleWork0 = work;
  // probing gets the high cap: only the search phase is throttled when
  // probing proved unproductive (see below)
  puzzleWorkLimit = PER_PUZZLE_WORK_HIGH;
  try {
    if (workExhausted) return grid;
    if (propagate(grid, W, H, rowClues, colClues) === 0) return grid;
    // Cheap gate: probing only pays when some line is tight enough that a
    // single wrong cell can contradict. Measure the tightest line; if even
    // it is loose, skip probing and go straight to the search.
    let minPlace = Infinity;
    {
      const lb = new Int8Array(Math.max(W, H));
      for (let y = 0; y < H; y++) {
        let u = false;
        for (let x = 0; x < W; x++) {
          lb[x] = grid[y * W + x];
          if (lb[x] === -1) u = true;
        }
        if (!u) continue;
        const t = countTotal(lb.subarray(0, W), rowClues[y]);
        if (t < minPlace) minPlace = t;
      }
      for (let x = 0; x < W; x++) {
        let u = false;
        for (let y = 0; y < H; y++) {
          lb[y] = grid[y * W + x];
          if (lb[y] === -1) u = true;
        }
        if (!u) continue;
        const t = countTotal(lb.subarray(0, H), colClues[x]);
        if (t < minPlace) minPlace = t;
      }
    }
    const doProbe = minPlace <= PROBE_MIN_PLACEMENTS;
    for (let round = 0; doProbe && round < PROBE_PASS_CAP; round++) {
      if (countUnknown(grid) === 0) break;
      const before = countUnknown(grid);
      const r = probePass(grid, W, H, rowClues, colClues);
      if (r === 0) return grid;
      if (r === 2) break;
      // probing that forces almost nothing is not productive on this
      // puzzle: stop spending passes on it and let the search have the time
      if (before - countUnknown(grid) < 5) break;
      if (propagate(grid, W, H, rowClues, colClues) === 0) return grid;
    }
    if (countUnknown(grid) === 0) return grid;
    // Puzzles where probing resolves most of the grid are the ones this
    // search can finish: give them a large budget. Puzzles where probing
    // leaves nearly everything unknown get a small budget, so they cannot
    // eat the run's wall time.
    puzzleWorkLimit =
      countUnknown(grid) * 4 < W * H ? PER_PUZZLE_WORK_HIGH : PER_PUZZLE_WORK_LOW;
    const state = { nodes: 0 };
    const solved = search(grid, W, H, rowClues, colClues, state);
    if (solved) return solved;
    return grid;
  } catch (e) {
    if (e instanceof BudgetOut) return grid;
    throw e;
  }
}

// ---------------------------------------------------------------------------
// I/O.
// ---------------------------------------------------------------------------
function parseClue(s) {
  s = (s || '').trim();
  if (s === '' || s === '0') return [];
  return s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim());
  while (lines.length && lines[lines.length - 1] === '') lines.pop();
  const parts = lines[0].split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const rowClues = [];
  for (let i = 0; i < H; i++) rowClues.push(parseClue(lines[1 + i]));
  const colClues = [];
  for (let i = 0; i < W; i++) colClues.push(parseClue(lines[1 + H + i]));
  return { W, H, rowClues, colClues };
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = fs
    .readdirSync(inputDir, { withFileTypes: true })
    .filter((d) => d.isDirectory() && /^i\d+$/.test(d.name))
    .map((d) => d.name)
    .sort();
  for (const id of ids) {
    const text = fs.readFileSync(path.join(inputDir, id, 'puzzle.txt'), 'utf8');
    const { W, H, rowClues, colClues } = parsePuzzle(text);
    let grid = solvePuzzle(W, H, rowClues, colClues);
    if (countUnknown(grid) === 0 && !verifyGrid(grid, W, H, rowClues, colClues)) {
      grid = new Int8Array(W * H).fill(0); // safety net, should not happen
    }
    const outDir = path.join(outputDir, id);
    fs.mkdirSync(outDir, { recursive: true });
    try {
      fs.chmodSync(outDir, 0o755);
    } catch (e) {}
    let out = '';
    for (let y = 0; y < H; y++) {
      let line = '';
      for (let x = 0; x < W; x++) line += grid[y * W + x] === 1 ? '#' : '.';
      out += line + '\n';
    }
    const outFile = path.join(outDir, 'solution.txt');
    fs.writeFileSync(outFile, out, 'utf8');
    try {
      fs.chmodSync(outFile, 0o644);
    } catch (e) {}
  }
}

main();
