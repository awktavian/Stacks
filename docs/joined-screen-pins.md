# Join the evidence before forgetting the witness

A screen is a predicate on a marked candidate. It is safe to use for
rejection only if every admissible true candidate survives it. In a finite
implementation, keep every surviving state identifier (or an exact symbolic
description of that set), not just a Boolean saying that some candidate passed.
An incomplete search is unknown, not an empty survivor set.

The checked Stacks interface in `StacksFrontier.Finite.JoinedScreenPins`
has separate contracts:

- **Refinement:** serial batches compose exactly by concatenating their
  predicates. Stronger screens can only shrink the set. For an adaptive
  run this is a statement about a fixed transcript; it does not say that
  changing the order of sensor selections preserves the transcript.
- **Rejection:** no witness survives *and* coverage and screen soundness
  justify interpreting emptiness as rejection.
- **Pin:** the surviving set is inhabited and its target image is a
  singleton. Pinning the requested value does not require recovering the
  entire state. Further screens preserve that pin only if some witness
  survives. A second surviving witness with a different value refutes it.
- **Exact projection through a join:** two branches that report the same
  readout must have a jointly admissible witness with that readout.
  Injectivity suffices but is not necessary. Projection before a join
  without this property gives only an outer approximation.

For linear Hodge readouts the equivalent marked-state test is that the
joint blind subspace lies in the kernel of the task. This is not a claim
that an unmarked spectral trace usually suffices. For example the diagonal
operators with entries (1,2) and (2,1) have identical heat traces but
disagree on the first marked coordinate. A screen may preserve a
trace without preserving that task.

For the [NPNEP voltage-tour fixture](https://github.com/awkronos/npnep/pull/166),
the surviving residues 2 and 3 pass the mod-3 and mod-2 tests separately.
Neither passes both. This is a small Lean regression in Stacks and was also
replayed in the fixed-order voltage solver. Adding a residue 5 option at
cost 1/3 gives a genuine joint witness, with cost 24 when lifted across
72 sheets in that fixture. Neither test alone certifies a tour, and the
fixture is not a statement about the full TSP solver.

For [BSD's E34 certificate](https://github.com/awkronos/bsd/pull/29), the
finite prime checks narrow the possible support, but an untested prime can
still survive. The exact arithmetic scale, rational normalization of the
analytic coefficient, and a proof excluding the remaining support have
different types and cannot stand in for each other. No new BSD closure
is asserted.

These are set-level screen composition and information-loss theorems,
not an identification of every screen stack with a geometric stack.
Actual chart descent still requires its overlap maps and coherence.
The external fixtures document applications; this change does not add
dependent imports or deploy code in Hodge, NPNEP, or BSD.
