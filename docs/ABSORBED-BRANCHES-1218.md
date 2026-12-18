# Branches absorbed into the default branch on 2026-12-18

Tim, 2026-12-18: "Get all branches merged/consolidated and pushed. Get onto mainline." and "Delete all local/remote refs all repos." Every tip below is a parent of a tree-preserving merge on the default branch, so its full history is reachable from it and the branch ref was deleted. The default branch's files were NOT changed by these merges. To read what a tip carried: `git diff $(git merge-base <tip> <tip>^1)..<tip>` or `git log -p <tip>`.

Class is the trial merge against the default branch at absorb time: IDENTICAL (nothing new), CLEAN_NEW (merges clean and adds content that is NOT on the default branch), CONFLICT, NOBASE (unrelated history). `content-head` marks tips whose clean merge is stacked in the unbuilt content head named at the end of each batch: `git diff <batch base>..<content head>` is their combined content, never compiled.

## Batch 2026-12-18T16:05Z on base 9c8db334c3ef

| ref(s) | tip | PR | class | content head | date | conflicting paths | last subject |
|---|---|---|---|---|---|---|---|
| lane/CANON-MERGE-STACKS-HELD-1211 | 077a6c65cde8 |  | CONFLICT | no | 2026-12-11 | StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/SpecOrder.lean | HELD (not compiled): extract ord_eq_ringOrd_germ into OrderOfGerm and narrow SpecOrder's i |
| studio-compile/STACKS-TRUNK-REPAIR-1211 | 807385873ff5 |  | CONFLICT | no | 2026-12-11 | StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ChangeOfRingsAdjunction.lean | studio-checkpoint: staged bytes compiled from refs/heads/studio-compile/STACKS-TRUNK-REPAI |
| lane/STACKS-HELD-DESCENT-1211 | 5aaa193b9a2a |  | CONFLICT | no | 2026-12-11 | StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/SpecOrder.lean | stacks: canonical-checkout variant of SpecOrder (shorter proof via ord_eq_ringOrd_germ (V  |
| bank/1120/STACKSFIX-1212-dirt | ede99642cc90 |  | CLEAN_NEW | content-head | 2026-12-12 |  | bank: STACKSFIX-1212 dirt 1120 |
| lane/WEILCHERN-VERIFY-1213<br>studio-compile/WEILCHERN-VERIFY-1213 | c2a4d1cdcb02 |  | CLEAN_NEW | content-head | 2026-12-12 |  | STACKS-WEILCHERN-1207: weaken (A9) hypotheses in Tag 0FVT descent to (A8) [no-closure-gate |
| studio-compile/HODGETOOLS-1213-stacks | 6505902dfa4f |  | CLEAN_NEW | content-head | 2026-12-13 |  | studio-checkpoint: staged bytes compiled from refs/heads/studio-compile/HODGETOOLS-1213-st |
| studio-compile/CX-CHAIN-STACKS-1214 | 8fb3c7ed4a33 |  | CONFLICT | no | 2026-12-14 | StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ChangeOfRingsAdjunction.lean | studio-checkpoint: staged bytes compiled from refs/heads/studio-compile/CX-CHAIN-STACKS-12 |
| dot/inertia-transporter | 5ba343137c24 |  | IDENTICAL | no | 2026-12-15 |  | Retain arrow fibers and stabilizers under pointwise descent charts |
| dot/stack-linear-blindspots | 7a6b8acb4cc6 |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/LinearBlindspots.lean | Prove exact joined blindspots and optimal missing-coordinate design |
| dot/cut-uncrossing-slack | f2b8c7385632 |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/CutUncrossing.lean | Prove exact cut uncrossing slack and tight-cut closure |
| dot/projective-seams-and-collisions | 307d6afd6721 |  | CONFLICT | no | 2026-12-15 | StacksFrontier.lean | Prove projective seam ratios and a collision-free half twist |
| dot/cayley-regular-action-boundary | 570111f5fb01 |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/CayleyRegularAction.lean | Prove exact Cayley right-step word obstruction |
| dot/continuum-trajectory-order | e6ad39f0f413 |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/TrajectoryOrder.lean | Prove collision-free line trajectories preserve order |
| dot/realification-torsion-obstruction | 61b67c392462 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Prove torsion is invisible to additive real charts |
| dot/coarse-fluctuation-variance | 7235becc846f |  | CLEAN_NEW | content-head | 2026-12-15 |  | Prove coarse mean blind spot and exact retained fluctuation |
| dot/quotient-move-path-lifting | 387e44c88e19 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Certify move barriers and safe quotient path lifting |
| dot/partition-quadrature-budget | 76404cf66ac3 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Certify representative quadrature and centroid remainder |
| dot/exact-lp-seam-recombination | 9ac281f859db |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/Geometry.lean | Check exact LP gluing and preservation of three local marginals |
| dot/stabilizer-action-interface | 003c4f108adb |  | CONFLICT | no | 2026-12-15 | StacksFrontier/Finite/Geometry.lean | Integrate stabilizer intersections, relative orbits, and orbit averaging |
| dot/prime-counter-transforms | f4c8fd4986ba |  | CLEAN_NEW | content-head | 2026-12-15 |  | Prove prime counter scaling and uniform exponent reconstruction |
| dot/involution-trace-separation | 67db463b653c |  | CLEAN_NEW | content-head | 2026-12-15 |  | Certify exact and sharp involution trace demixing |
| dot/geometric-sum-dag | 48baa463cd84 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Prove shared geometric-sum block recurrence |
| dot/piecewise-atlas-gluing | e3f06b691051 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Certify piecewise approximation seam and glued gain |
| dot/persistent-label-seam | 86135b3849e4 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Prove chart-aware persistent decoding and seam obstruction |
| dot/guarded-tape-packing | 4d1783256608 |  | CLEAN_NEW | content-head | 2026-12-15 |  | Certify exact guard lifting to products of tape cells |
| dot/vertex-link-winding | 4192e3c415e0 |  | CONFLICT | no | 2026-12-15 | lakefile.toml | Certify integer winding on ordered nonzero vertex links |
| dot/hodge-compass-descent | e1adf769df22 |  | CLEAN_NEW | content-head | 2026-12-16 |  | Check four integer monomial lattice reductions |
| dot/joined-screen-pins | 95b75b27033e |  | CONFLICT | no | 2026-12-16 | StacksFrontier.lean StacksFrontier/Finite/JoinedScreenPins.lean | Preserve joint witnesses across stacked screens |
| dot/stacks-character-merge-ready | 652dd4283312 |  | IDENTICAL | no | 2026-12-17 |  | Merge current Stacks registrations without dropping either finite carrier |
| dot/finite-polynomial-chart-descent-1217 | 5d51339d0e5d |  | CONFLICT | no | 2026-12-17 | StacksFrontier.lean | Prove finite polynomial chart witness descent |
| dot/star-pairing-descent-1217 | 1973699a3c56 |  | CONFLICT | no | 2026-12-17 | StacksFrontier.lean | Prove star transport by separating pairing tests |

Unbuilt content head: `865ac08e8a2947c3ecdd39f5fe757bfe4ce5b46b` stacks the 14 CLEAN_NEW tips marked above on base `9c8db334c3ef`; apply with `git diff 9c8db334c3ef..865ac08e8a29 | git apply --3way` and build.
