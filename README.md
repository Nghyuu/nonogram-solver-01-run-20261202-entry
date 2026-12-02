# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Nghyuu/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Nghyuu/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A fast, fully deterministic nonogram solver in a single `main.ts`
(Node 22, standard library only, no dependencies).

## How it works

1. **Line solver** — for one row or column, a forward/backward dynamic
   program over (cells used, blocks placed) finds exactly which cells are
   filled in every placement consistent with the known cells and which are
   empty in every such placement. Cells forced either way are fixed.
2. **Propagation** — rows and columns are re-solved from a queue until no
   line changes any more.
3. **Probing** — unknown cells in the lines with the fewest consistent
   placements are tried both ways (with propagation); a contradiction
   forces the opposite value. Repeated until a full pass changes nothing.
4. **Backtracking** — when propagation and probing stall, the solver
   branches on the unknown cell of the line with the fewest consistent
   placements, choosing the cell whose filled/empty placement counts split
   most evenly and trying the likelier value first.

All budgets are counted in work (line-solver calls and search nodes), never
in wall-clock time, so two runs produce byte-identical output. If the work
budget runs out on a puzzle, a valid-format grid is still written for it.

## Running

    node main.ts

Reads `$MAKEFUN_INPUT_DIR` (default `/input`) and writes
`$MAKEFUN_OUTPUT_DIR` (default `/output`), one `solution.txt` per instance
(`#` filled, `.` empty, one line per row).

## Practice results

Solves 6/10 of the kit practice set in ~8 s total (house baseline
line-guess 1.0.0 solves 2/10 on the same set).
