module

public import Mathlib.RingTheory.Depth.Basic
public import StacksFrontier.RingTheory.Depth.ExtAlongIdeal

/-!
# `Module.depth` is Mathlib's `Ideal.depth` for finite modules over Noetherian rings

The library's depth `Module.depth R I M` (Stacks 00LI) is the supremum of the lengths of the
`M`-regular sequences in `I`, or `⊤` when `I • M = M`, for any module `M` over any commutative
ring. Mathlib's `Ideal.depth I M` is defined by the vanishing of `Ext^i_R(R ⧸ I, M)`, for `M` in
`ModuleCat.{v} R` with `[Small.{v} R]`. For a finite module over a Noetherian ring the two agree
by Rees' theorem (`Module.natCast_le_depth_iff_forall_subsingleton_ext`), in both branches: when
`I • M = M` both are `⊤`.

## Main results

* `Module.depth_eq_ideal_depth`: `Module.depth R I M = I.depth (ModuleCat.of R M)` for a finite
  module over a Noetherian ring.
* `Module.depth_maximalIdeal_eq_isLocalRing_depth`: the same along the maximal ideal of a
  Noetherian local ring, against `IsLocalRing.depth`.

## Implementation notes

These are the bridge lemmas a migration of the library's `Module.depth` statements to Mathlib's
notion needs. Outside finite modules over Noetherian rings the two notions differ, so statements
in that generality keep `Module.depth`.

## References

* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
* [Stacks Project, Tag 00LW](https://stacks.math.columbia.edu/tag/00LW)
-/

@[expose] public section

universe u v

namespace Module

/-- **`Module.depth` is Mathlib's `Ideal.depth`** for a finite module over a Noetherian ring:
by Rees' theorem both are the supremum of the `n` with `Ext^i_R(R ⧸ I, M) = 0` for all
`i < n`. -/
theorem depth_eq_ideal_depth {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R]
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.depth R I M = I.depth (ModuleCat.of R M) :=
  ENat.eq_of_forall_natCast_le_iff fun n ↦
    (natCast_le_depth_iff_forall_subsingleton_ext I M n).trans
      ⟨fun h ↦ le_sSup fun i hi ↦ h i (mod_cast hi),
        fun h _ hi ↦ ModuleCat.subsingleton_ext_of_lt_depth ((Nat.cast_lt.mpr hi).trans_le h)⟩

/-- The depth of a finite module over a Noetherian local ring along the maximal ideal is
Mathlib's `IsLocalRing.depth`. -/
theorem depth_maximalIdeal_eq_isLocalRing_depth {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    Module.depth R (IsLocalRing.maximalIdeal R) M = IsLocalRing.depth (ModuleCat.of R M) :=
  depth_eq_ideal_depth _ M

end Module
