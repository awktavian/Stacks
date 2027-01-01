module

public import Mathlib.CategoryTheory.CofilteredSystem
public import StacksFrontier.Algebra.MittagLeffler.InverseSystem

/-!
# Directed inverse systems of sets as functors

`DirInvSystem A` presents an inverse system of sets over a preorder `I` by its transition maps
`A j → A i` for `i ≤ j`. Mathlib works with functors `Iᵒᵖ ⥤ Type _` instead, and its
Mittag-Leffler condition is `CategoryTheory.Functor.IsMittagLeffler`. This file attaches its
functor to an inverse system and shows that over a directed preorder the two Mittag-Leffler
conditions agree. It is the bridge along which statements about `DirInvSystem.IsMittagLeffler`
(Stacks 0595) move to Mathlib's notion.

## Main definitions

* `DirInvSystem.functor`: the functor `Iᵒᵖ ⥤ Type v` of an inverse system.

## Main results

* `DirInvSystem.isMittagLeffler_iff_isMittagLeffler_functor`: over a directed preorder, an
  inverse system is Mittag-Leffler exactly when its functor is, in the sense of
  `CategoryTheory.Functor.IsMittagLeffler`.
* `DirInvSystem.nonempty_sections_functor`: Stacks 0597 read through that equivalence, a
  Mittag-Leffler functor of nonempty sets over a countable directed preorder has a section.

## References

* [Stacks Project, Tag 0595](https://stacks.math.columbia.edu/tag/0595)
* [Stacks Project, Tag 0597](https://stacks.math.columbia.edu/tag/0597)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v

namespace DirInvSystem

variable {I : Type u} [Preorder I] {A : I → Type v}

/-- The functor `Iᵒᵖ ⥤ Type v` of an inverse system of sets: `A i` at `i`, and the transition
map `A j → A i` on the arrow `op j ⟶ op i` given by `i ≤ j`. -/
@[simps obj]
def functor (S : DirInvSystem A) : Iᵒᵖ ⥤ Type v where
  obj i := A i.unop
  map f := ↾(S.φ (leOfHom f.unop))
  map_id i := by ext x; exact S.φ_self i.unop x
  map_comp f g := by ext x; exact (S.φ_comp (leOfHom g.unop) (leOfHom f.unop) x).symm

@[simp]
theorem functor_map_apply (S : DirInvSystem A) {i j : Iᵒᵖ} (f : i ⟶ j) (x : A i.unop) :
    S.functor.map f x = S.φ (leOfHom f.unop) x :=
  rfl

/-- **The Mittag-Leffler condition is Mathlib's.** Over a directed preorder an inverse system of
sets is Mittag-Leffler exactly when its functor `Iᵒᵖ ⥤ Type v` is, in the sense of
`CategoryTheory.Functor.IsMittagLeffler`: the images of the `A k → A i` for `k ≥ j` stabilise
exactly when the image of `A j → A i` lies in all of them. -/
theorem isMittagLeffler_iff_isMittagLeffler_functor [IsDirected I (· ≤ ·)] (S : DirInvSystem A) :
    S.IsMittagLeffler ↔ S.functor.IsMittagLeffler := by
  constructor
  · intro h i
    obtain ⟨j, hij, hj⟩ := h i.unop
    refine ⟨op j, (homOfLE hij).op, fun k g ↦ ?_⟩
    obtain ⟨m, hjm, hkm⟩ := directed_of (· ≤ ·) j k.unop
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ : S.φ hij x ∈ Set.range (S.φ (hij.trans hjm)) := (hj m hjm).symm ▸ ⟨x, rfl⟩
    exact ⟨S.φ hkm y, (S.φ_comp (leOfHom g.unop) hkm y).trans hy⟩
  · intro h i
    obtain ⟨j, f, hf⟩ := h (op i)
    refine ⟨j.unop, leOfHom f.unop, fun k hk ↦ Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨S.φ hk x, S.φ_comp _ hk x⟩
    · exact hf (homOfLE ((leOfHom f.unop).trans hk)).op

/-- **Stacks 0597 for Mathlib's Mittag-Leffler condition.** If the functor of an inverse system
of nonempty sets over a countable directed preorder is Mittag-Leffler, it has a section. -/
theorem nonempty_sections_functor [Countable I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (S : DirInvSystem A) (hML : S.functor.IsMittagLeffler) (hne : ∀ i, Nonempty (A i)) :
    S.functor.sections.Nonempty := by
  obtain ⟨a, ha⟩ := S.nonempty_limit_of_isMittagLeffler
    ((isMittagLeffler_iff_isMittagLeffler_functor S).mpr hML) hne
  exact ⟨fun j ↦ a j.unop, fun {_ _} f ↦ ha (leOfHom f.unop)⟩

end DirInvSystem
