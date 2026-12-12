# STACKSFIX-1212 RESUME

## State (round 1 FINAL, 2026-12-12T08:2xZ)
- LANDED: PR awktavian/Stacks#1 squash-merged 08:08:53Z; origin/main =
  6d8e6727136f821c6324a670f41527f1fe90be63 carries the LinearlyAdequateNotProjective
  fix (verified by reading the repaired line 657 off origin/main; authored lane commit
  c4ad2acfc; kernel receipts in its message).
- Build evidence: ssc-STACKSFIX-1212-1797059956 checkpoint 548e9479efb4 rc 0 class ok,
  compiler_ran, probe-ledger verdict=PASS; all 74 module declarations standard-three.
- open-math verify --project stacks: refresh demand PERSISTED on the producer
  (run_id 35fbc767-2f50-4b70-bc86-9a3428d70bbb, returncode 75, state deferred,
  reason formal_build_slots_full — Studio slot pool saturated, load 1-min 165.8 @07:31Z).
  NEXT ROUND: after a producer tick completes at head >= 6d8e6727136f, read the stacks
  row back (~/.kagami/proof-index/index.json mirror, or ssh Studio); expected: the
  :657:32 mismatch line is gone and sorry_count reflects 0.

## Sweep (5 shallow-cone same-class files) — reverted, not lost
- Files: IProjective:322, Laurent:56, GradedModuleEquivariantComparison:694,
  FinsuppPermutationInvariants:37,41, VariablePresentation:202 — all renames
  byte-identical to upstream AxiomMath/Stacks (bodies saved:
  /tmp/STACKSFIX-1212/up-{IProjective,Laurent,GradedModuleEquivariantComparison,
  FinsuppPermutationInvariants,VariablePresentation}.lean).
- Studio-pinned proof attempt ssc-STACKSFIX-1212-1797061641 (checkpoint d75b4519942a):
  refused:builder, rc 143, compiler_ran=true, modules_built=[] at wall_s 1836.8 —
  slot starvation, NOT a content red; commit refused honestly. Re-run under a quieter
  window with: studio-seat-compile.py --host studio --checkpoint --modules
  StacksFrontier.Algebra.Module.IProjective <4 more>; note Mini auto-route fails
  repo_not_checked_out_on_studio (rc 71), so pin --host studio.
- Remaining ~20 deeper-cone sites: listed with exact file:line in RESULT.json F4 + R1.

## Measured context (carried into findings)
- Canonical Studio stacks checkout: 2,565 built oleans vs 62,976 tracked modules (~4%);
  tracked source has ZERO sorry tokens; crown module (StacksCore/GroupTheory/SpecificGroups/
  Cyclic/Basic.lean) has no canonical olean either — producer cap/starvation, not code.
- Repo has no GitHub Actions and main is unprotected — PR route's "required checks" are
  the Studio kernel receipts above.
