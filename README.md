# Nonogram Solver — entry 2

[![Bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Nghyuu/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Nghyuu/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Exact nonogram solver for make.fun `nonogram-solver-01-run-20261202`.

## What it does

- **Exact line solving.** Each row/column is solved by a forward/backward
  counting DP over its clue: it counts consistent placements (capped at
  2^53) and forces every cell that is filled in all of them or in none of
  them. Forced-empty and contradiction (count 0) stay exact even when the
  count is capped; forced-filled is only concluded on exact counts.
- **Queue propagation** to a fixed point, with an undo trail.
- **Single-cell probing.** For every unknown cell, both values are tried
  with propagation; if one side contradicts, the other is forced. This is
  what cracks the medium puzzles that plain propagation leaves untouched
  (it forces 251 cells on practice i005, leaving 26 unknowns).
- **Backtracking search.** When propagation and probing stall, it branches:
  if the most constrained line has at most 32 placements it branches on
  whole line placements (best first, scored by agreement with the crossing
  lines); otherwise it branches on the single cell whose filled fraction
  (row and column averaged) is closest to one half, majority value first.
- **Work-budgeted, deterministic.** The search counts line evaluations and
  branch nodes, never reads the clock and uses no randomness, so two runs
  produce byte-identical output. Each puzzle gets a work budget by size;
  when it is exhausted the best-effort propagation grid is written, so
  every instance is always answered in the stated format.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input>/<id>/puzzle.txt`, writes `<output>/<id>/solution.txt`
(`#` filled, `.` empty, one line per row). Node 22, standard library only,
single file.

## Practice score

6/10 — 600,000 (i001–i006 solved; i007–i010, the 60–70-a-side puzzles,
resist propagation, probing and branching alike: a single branch moves the
unknown count by ~1 and probing forces ~0 cells, so no foothold). Total
wall time on the practice set: ~13 s.
