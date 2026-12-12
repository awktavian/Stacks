module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace Stacks.Chow

/-- The order of vanishing at a codimension-one point of the rational function represented by a
section `t` on an open neighbourhood is the order of vanishing, in the sense of `Ring.ord`, of
the germ of `t` in the local ring. -/
theorem ord_eq_ringOrd_germ {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {ξ : Y} (hco : coheight ξ = 1)
    {V : Y.Opens} [Nonempty V] (hξV : ξ ∈ V) (t : Γ(Y, V)) (ht : t ≠ 0)
    {n : ℕ} (hn : Ring.ord (Y.presheaf.stalk ξ) ((Y.presheaf.germ V ξ hξV).hom t) = n) :
    Y.ord (Y.germToFunctionField V t) ξ = n := by
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk ξ) := krullDimLE_of_coheight_le hco.le
  have hgerm : (Y.presheaf.germ V ξ hξV).hom t ≠ 0 :=
    fun h => ht (germ_injective_of_isIntegral Y ξ hξV (by simpa using h))
  have hff : Y.germToFunctionField V t ≠ 0 := fun h =>
    ht (Scheme.germToFunctionField_injective Y V (by simpa using h))
  rw [Scheme.ord_eq_iff hco hff]
  show (Ring.ordFrac (Y.presheaf.stalk ξ)) _ = _
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y hξV t,
    Ring.ordFrac_eq_ord _ hgerm,
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero hgerm) hn]

end Stacks.Chow

end
