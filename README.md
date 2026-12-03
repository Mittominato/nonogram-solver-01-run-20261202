# nonogram-solver-01-run-20261202

A nonogram solver for the make.fun bounty [nonogram-solver-01-run-20261202](https://make.fun/c/nonogram-solver-01-run-20261202).

[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Mittominato/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Mittominato/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![Score](https://make.fun/badge/nonogram-solver-01-run-20261202/Mittominato/nonogram-solver-01-run-20261202/score.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)

Exact line solving by forward/backward dynamic programming, propagation to a
fixed point, full probing (both values of every unknown cell, keeping the
intersection of the two fixpoints), and depth-first search with probing at
every node, Luby restarts and probing-gain branching. Deterministic: the
search budget is counted in work, never in wall clock time.

Run: `node main.ts` (Node 22). Reads `$MAKEFUN_INPUT_DIR` (default `/input`),
writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (default `/output`).
