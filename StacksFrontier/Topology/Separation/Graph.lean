module

public import Mathlib.Basic.Rel
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The graph of a continuous map to a Hausdorff space

## Main results

* `StacksFrontier.isClosed_graph_of_continuous` (Stacks 08ZF; Mathlib's
  `Continuous.isClosed_graph`): the graph of a continuous map into a Hausdorff space is closed
  in the product.
-/

@[expose] public section

/-- **Stacks 08ZF.** The graph of a continuous map `f : X → Y` into a Hausdorff space is a
closed subset of `X × Y`: it is the equaliser of `f ∘ Prod.fst` and `Prod.snd`.

Mathlib now provides exactly this statement as `Continuous.isClosed_graph`
(`Mathlib.Topology.Separation.Hausdorff`, with `f.graph = Function.graph f`), so the local copy
lives under the `StacksFrontier` namespace to carry the Stacks tag without a name clash. -/
@[stacks 08ZF]
theorem StacksFrontier.isClosed_graph_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosed (Function.graph f) :=
  isClosed_eq (hf.comp continuous_fst) continuous_snd
