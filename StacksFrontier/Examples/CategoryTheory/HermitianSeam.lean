module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Hermitian seams on a topological vector bundle

This consumer of Mathlib's bundle construction adds overlap preservation of the
fiber pairing. It does not construct a smooth connection or twisted Hodge theory.
-/

@[expose] public section

namespace StacksFrontier.Examples.HermitianSeam

variable {B E ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The underlying topological bundle is realized by Mathlib's bundle core.
The extra seam axiom specifies exactly when the model Hermitian pairing
agrees across charts. -/
structure HermitianSeams where
  core : VectorBundleCore ℂ B E ι
  pair_covariant : ∀ i j x, x ∈ core.baseSet i ∩ core.baseSet j → ∀ v w,
    inner ℂ (core.coordChange i j x v) (core.coordChange i j x w) =
      inner ℂ v w

theorem reverse_seam (Z : HermitianSeams (B := B) (E := E) (ι := ι))
    (i j : ι) (x : B) (hi : x ∈ Z.core.baseSet i) (hj : x ∈ Z.core.baseSet j)
    (v : E) :
    Z.core.coordChange j i x (Z.core.coordChange i j x v) = v := by
  rw [Z.core.coordChange_comp i j i x ⟨⟨hi, hj⟩, hi⟩, Z.core.coordChange_self i x hi]

/-- The chart cocycle realizes an actual topological vector bundle. -/
theorem realize_vectorBundle (Z : HermitianSeams (B := B) (E := E) (ι := ι)) :
    VectorBundle ℂ E Z.core.Fiber :=
  inferInstance

#print axioms reverse_seam
#print axioms realize_vectorBundle

end StacksFrontier.Examples.HermitianSeam
