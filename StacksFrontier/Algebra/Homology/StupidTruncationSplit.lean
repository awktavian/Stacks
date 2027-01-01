module

public import StacksFrontier.Algebra.Homology.StupidTruncation

/-!
# A complex with vanishing first differential splits off its bottom term

Let `K` be a cochain complex in an abelian category, concentrated in degrees `≥ 0`, whose
differential `K⁰ ⟶ K¹` vanishes. Then `K` is the direct sum of its bottom term placed in degree
`0` and its brutal truncation `σ^{≥1}K`:

`K ≅ (single 0).obj K⁰ ⊞ σ^{≥1}K`.

## Main results

* `StacksDraft.StupidTruncation.nonempty_iso_single_biprod_stupidTrunc`: the decomposition.

## Implementation notes

The short exact sequence `0 ⟶ σ^{≥1}K ⟶ σ^{≥0}K ⟶ (single 0).obj K⁰ ⟶ 0` of
`StacksDraft.StupidTruncation.stupidTruncGEShortComplex_shortExact` acquires a section as soon as
the differential out of degree `0` vanishes: the inclusion of `K⁰` in degree `0` is then a chain
map. A short exact sequence with a section of its quotient map splits
(`CategoryTheory.ShortComplex.Splitting.ofExactOfSection`), and the inclusion `σ^{≥0}K ⟶ K` is
an isomorphism because `K` is concentrated in degrees `≥ 0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

namespace StacksDraft.StupidTruncation

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- **A complex concentrated in degrees `≥ 0` with vanishing differential `K⁰ ⟶ K¹` is the direct
sum of `K⁰` in degree `0` and of its brutal truncation `σ^{≥1}K`.** -/
theorem nonempty_iso_single_biprod_stupidTrunc [K.IsStrictlyGE 0] (hd : K.d 0 1 = 0) :
    Nonempty (K ≅ (single C (.up ℤ) 0).obj (K.X 0) ⊞ K.stupidTrunc (embeddingUpIntGE 1)) := by
  let S := stupidTruncGEShortComplex K 0
  have hS : S.ShortExact := stupidTruncGEShortComplex_shortExact K 0
  have hd0 : (K.stupidTrunc (embeddingUpIntGE 0)).d 0 1 = 0 := by
    rw [stupidTruncGE_d_eq K 0 0 1 le_rfl (by omega), hd, zero_comp, comp_zero]
  let s : (single C (.up ℤ) 0).obj (K.X 0) ⟶ K.stupidTrunc (embeddingUpIntGE 0) :=
    mkHomFromSingle (stupidTruncGEXIso K 0 0 le_rfl).inv fun k hk => by
      obtain rfl : k = 1 := by simpa using hk.symm
      rw [hd0, comp_zero]
  have hs : s ≫ S.g = 𝟙 _ := by
    apply from_single_hom_ext
    change s.f 0 ≫ (stupidTruncGEπ K 0).f 0 = 𝟙 _
    rw [mkHomFromSingle_f, stupidTruncGEπ_f, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id]
  exact ⟨(asIso (ιStupidTrunc K (embeddingUpIntGE 0))).symm ≪≫
    (ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f).isoBinaryBiproduct ≪≫
    biprod.braiding _ _⟩

end StacksDraft.StupidTruncation

end
