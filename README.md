# Rubik Solver — two-phase search with a corner PDB bound

[![Competition](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/ncanranger/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/ncanranger/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A 3x3x3 solver for the make.fun rubiks-cube-solver-01 bounty (Node 22,
builtins only, one `main.ts`). It reads `/input/<id>/cube.txt` facelet
strings and writes `/output/<id>/solution.txt` move strings in the
half-turn metric.

## How it works

- **Kociemba two-phase search.** Phase 1 brings the cube into the subgroup
  H (orientations solved, slice edges home) over the twist / flip / slice
  coordinates; phase 2 finishes inside H over corner-permutation,
  edge-permutation and slice-permutation coordinates. All move tables and
  pruning tables are generated at startup — the repository ships code only.
- **Rotation-normalized 2x2 corner pattern database.** A 3,674,160-state
  corner PDB (built by BFS at startup, max distance 11) bounds the
  remaining *total* solution length inside the phase-1 enumeration. It
  captures the corner permutation+orientation interaction that the
  separate corner-perm and twist tables miss, and prunes phase-1 subtrees
  that cannot beat the incumbent. It is only consulted when the remaining
  total length is below 11, and its admissibility was validated (prefix
  check on known solutions, Lipschitz check, U/R/F scramble check).
- **Anytime optimal-length improvement.** A first complete solution seeds
  an incumbent; the solver then enumerates phase-1 prefixes depth by
  depth (up to depth 15) and keeps any completion that is strictly
  shorter, pruning with bounds that tighten the moment the incumbent
  improves.
- **Six frames.** The same search runs on three axis orientations of the
  cube (the subgroup is axis-dependent) and on the inverse cube (NISS);
  every frame shares the same optimal length but has a very different
  search tree, and a cheap win in any frame is found before an expensive
  depth is attempted anywhere.
- **Deterministic by construction.** Every budget is a node count, never a
  clock: two runs on the same input produce byte-identical output. A
  two-pass allocation gives every cube a starter budget (12M nodes), then
  spends the remaining pool (640M nodes total) on the cubes not yet at
  their lower bound.

On the kit's practice set this scores **716,323** (10/10 solved, wall
~38 s), above the house two-phase baseline of 564,967. Practice ceiling
is 838,982 (optimal lengths 18,16,17,16,18,15,18,17,17,16); this entry
solves 1 of the 10 cubes at its optimal length (i010, 16 moves) and the
rest at par+2 to par+4. Coverage data (printed to stderr per cube) shows
the search exhaustively covers phase-1 depths up to ~12 in all six
frames, while depths 13–15 are interrupted by the node budget; a 3.1x
node budget, phase-1 depth 14/15/16, and optimal phase-2 completions all
give the identical 716,323, so no cheap variation of this search finds
shorter solutions on this set — shorter solutions would need H-entry
beyond depth 16 or a different search (e.g. a full optimal IDA* or a
symmetry-reduced phase 1).

Robustness (from the internal SolAPI judge, 74/100): a failed starter is
retried on later passes (up to a 30-move recovery cap) instead of
abandoning the cube; completed (frame, depth) searches are cached and
never re-enumerated; accepted solutions are normalized (same-face and
commuting opposite-face merges) and verified against the original cube
before they can become the incumbent; the pass-2 allocation is clamped
to the remaining node pool; and the lower bound is the maximum of the
corner PDB distance, each frame's phase-1 bound, and each frame's
corner-perm distance.
