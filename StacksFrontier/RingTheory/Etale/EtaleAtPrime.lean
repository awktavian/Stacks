module

public import Mathlib.RingTheory.Etale.Locus
public import StacksCore.Tactic.StacksAttribute

/-!
# Étale ring maps and étaleness at a prime

[Stacks, Tag 00U1] calls a ring map `R → S` *étale* if it is of finite presentation and the naive
cotangent complex `NL_{S/R}` is quasi-isomorphic to zero, that is, `H_1(NL_{S/R}) = 0` and
`Ω_{S/R} = 0`; and it calls `R → S` *étale at a prime* `q ⊂ S` if `R → S_g` is étale for some
`g ∈ S` with `g ∉ q`.

Mathlib's `Algebra.Etale R S` is formal étaleness together with finite presentation, and
`Algebra.FormallyEtale R S` is by definition `Ω[S⁄R] = 0` together with
`H1Cotangent R S = H_1(NL_{S/R}) = 0`. So `Algebra.Etale` is the first half of Definition 00U1
literally; `Algebra.etale_iff_finitePresentation_and_naiveCotangent` spells this out.

The second half is Mathlib's `Algebra.IsEtaleAt R q`, formal étaleness of the stalk `S_q`. The
source's condition, `∃ g ∉ q, Algebra.Etale R (Localization.Away g)`, always implies it
(`Algebra.isEtaleAt_of_exists_notMem_etale`), and the two agree when `S` is finitely presented
over `R` (`Algebra.isEtaleAt_iff_exists_notMem_etale`), which carries the tag.

## Main results

* `Algebra.etale_iff_finitePresentation_and_naiveCotangent`: `R → S` is étale if and only if it is
  of finite presentation, `H_1(NL_{S/R}) = 0` and `Ω_{S/R} = 0`.
* `Algebra.isEtaleAt_iff_exists_notMem_etale`: for `S` finitely presented over `R`, formal
  étaleness of `S_q` over `R` is étaleness at `q` in the source's sense.

## References

* [Stacks Project, Tag 00U1](https://stacks.math.columbia.edu/tag/00U1)
-/

@[expose] public section

namespace Algebra

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable (S) in
/-- A ring map `R → S` is étale if and only if it is of finite presentation and the naive
cotangent complex `NL_{S/R}` is quasi-isomorphic to zero, that is, `H_1(NL_{S/R}) = 0` and
`Ω_{S/R} = 0`. -/
@[stacks 00U1 "First half of the definition: étale ring maps. `Algebra.Etale R S` is
`Algebra.FormallyEtale R S` (which is `Ω[S⁄R] = 0` together with `H1Cotangent R S = 0`, the first
homology of the naive cotangent complex) plus `Algebra.FinitePresentation R S`; this is the
source's definition literally."]
theorem etale_iff_finitePresentation_and_naiveCotangent :
    Algebra.Etale R S ↔ Algebra.FinitePresentation R S ∧
      Subsingleton (Algebra.H1Cotangent R S) ∧ Subsingleton Ω[S⁄R] := by
  rw [Algebra.etale_iff, Algebra.formallyEtale_iff]
  tauto

variable {R}

/-- If `R → S_g` is étale for some `g ∉ q`, that is, if `R → S` is étale at `q` in the sense of
Stacks 00U1, then the stalk `S_q` is formally étale over `R`. -/
theorem isEtaleAt_of_exists_notMem_etale {q : Ideal S} [q.IsPrime]
    (h : ∃ g ∉ q, Algebra.Etale R (Localization.Away g)) : Algebra.IsEtaleAt R q := by
  obtain ⟨g, hg, hE⟩ := h
  have hsub := Algebra.basicOpen_subset_etaleLocus_iff (R := R) (A := S) (f := g) |>.mpr
    hE.formallyEtale
  exact hsub (show (⟨q, ‹_›⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.basicOpen g from hg)

/-- For `S` of finite presentation over `R`, the stalk `S_q` is formally étale over `R` if and
only if `R → S_g` is étale for some `g ∉ q`, which is the source's definition of étaleness at the
prime `q`. Here `S_g` is `Localization.Away g`, an `R`-algebra through `R → S → S_g`. -/
@[stacks 00U1 "Second half of the definition: étale at a prime `q`, which the source defines as
`∃ g ∉ q, Algebra.Etale R (Localization.Away g)`. This is Mathlib's `Algebra.IsEtaleAt R q`
(formal étaleness of `S_q`) for `S` of finite presentation over `R`; for any `S` the source's
condition implies Mathlib's, by `Algebra.isEtaleAt_of_exists_notMem_etale`."]
theorem isEtaleAt_iff_exists_notMem_etale [Algebra.FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] : Algebra.IsEtaleAt R q ↔ ∃ g ∉ q, Algebra.Etale R (Localization.Away g) :=
  ⟨fun _ ↦ Algebra.exists_etale_of_isEtaleAt q, isEtaleAt_of_exists_notMem_etale⟩

end Algebra
