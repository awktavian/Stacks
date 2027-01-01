module

public import StacksFrontier.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Quasi-regularity does not depend on the order of the sequence

The canonical map `Φ_M` of Stacks tag 061N is attached to the ideal `J = (f_1, …, f_c)` and to the
family `f`; permuting the family permutes the variables `X_i`. So an `M`-quasi-regular sequence
stays `M`-quasi-regular in any order, for every module `M` over every commutative ring. Regular
sequences do not have this property in general, but over a local Noetherian ring every reordering
of a quasi-regular sequence in the maximal ideal is regular.

## Main results

* `RingTheory.Sequence.injective_quasiRegularCanonicalMap_comp_equiv`: injectivity of the
  canonical map is unchanged by reindexing the family.
* `RingTheory.Sequence.isQuasiRegular_iff_of_perm`: `IsQuasiRegular M` is invariant under
  `List.Perm`.
* `RingTheory.Sequence.IsQuasiRegular.isRegular_of_perm`: over a local Noetherian ring, every
  reordering of a quasi-regular sequence in the maximal ideal is regular.

## References

* [Stacks Project, Tag 061P](https://stacks.math.columbia.edu/tag/061P)
-/

@[expose] public section

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Reindexing the family does not change the ideal it generates. -/
theorem Jid_comp_equiv {c c' : ℕ} (σ : Fin c' ≃ Fin c) (f : Fin c → R) :
    Jid (f ∘ σ) = Jid f := by
  rw [Jid, Jid, σ.surjective.range_comp]

/-- A monomial in the reindexed family is the monomial with the exponents carried along. -/
theorem fpow_comp_equiv {c c' : ℕ} (σ : Fin c' ≃ Fin c) (f : Fin c → R) (e : Fin c' →₀ ℕ) :
    fpow f (e.equivMapDomain σ) = fpow (f ∘ σ) e := by
  unfold fpow
  rw [← Equiv.prod_comp σ]
  simp [Finsupp.equivMapDomain_apply]

/-- Carrying exponents along a reindexing keeps the total degree. -/
theorem qrMdeg_equivMapDomain {c c' : ℕ} (σ : Fin c' ≃ Fin c) (e : Fin c' →₀ ℕ) :
    qrMdeg (e.equivMapDomain σ) = qrMdeg e := by
  unfold qrMdeg
  rw [← Equiv.sum_comp σ]
  simp [Finsupp.equivMapDomain_apply]

/-- Injectivity of the canonical map is inherited by every reindexing of the family. -/
theorem injective_quasiRegularCanonicalMap_comp_equiv {c c' : ℕ} (σ : Fin c' ≃ Fin c)
    {f : Fin c → R} (hinj : Function.Injective (quasiRegularCanonicalMap (M := M) f)) :
    Function.Injective (quasiRegularCanonicalMap (M := M) (f ∘ σ)) := by
  classical
  refine injective_of_mem_of_sum_fpow_smul_mem fun n S s hdeg hrel e he => ?_
  rw [Jid_comp_equiv]
  refine mem_of_sum_fpow_smul_mem_of_unique hinj n S (fun e => e.equivMapDomain σ) s
    (fun e he => (qrMdeg_equivMapDomain σ e).trans (hdeg e he)) ?_ e he
    (fun e' _ h => (Finsupp.equivCongrLeft σ).injective h)
  rw [JpowM, Jid_comp_equiv] at hrel
  rw [JpowM]
  simpa only [fpow_comp_equiv] using hrel

/-- Two lists that are permutations of each other are reindexings of each other. -/
theorem exists_equiv_getElem_of_perm {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ σ : Fin l'.length ≃ Fin l.length, ∀ i : Fin l'.length, l'[i] = l[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨(finSuccEquiv _).trans (σ.optionCongr.trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hσ j
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp
    · simp
    · have h : Equiv.swap (0 : Fin (l.length + 2)) 1 k.succ.succ = k.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))
      change (x :: y :: l)[k.succ.succ] =
        (y :: x :: l)[Equiv.swap (0 : Fin (l.length + 2)) 1 k.succ.succ]
      rw [h]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ, hσ⟩ := ih₁
    obtain ⟨τ, hτ⟩ := ih₂
    exact ⟨τ.trans σ, fun i => (hτ i).trans (hσ (τ i))⟩

/-- Every reordering of an `M`-quasi-regular sequence is `M`-quasi-regular. -/
theorem IsQuasiRegular.of_perm {rs rs' : List R} (h : IsQuasiRegular M rs) (hp : rs.Perm rs') :
    IsQuasiRegular M rs' := by
  obtain ⟨σ, hσ⟩ := exists_equiv_getElem_of_perm hp
  have hf : (fun i : Fin rs'.length => rs'[i]) = (fun i : Fin rs.length => rs[i]) ∘ σ :=
    funext hσ
  have key : ∀ g : Fin rs'.length → R, g = (fun i : Fin rs.length => rs[i]) ∘ σ →
      Function.Injective (quasiRegularCanonicalMap (M := M) g) := by
    rintro _ rfl
    exact injective_quasiRegularCanonicalMap_comp_equiv σ h.injective
  exact ⟨key _ hf, quasiRegularCanonicalMap_surjective _⟩

/-- **Quasi-regularity is independent of the order.** -/
theorem isQuasiRegular_iff_of_perm {rs rs' : List R} (hp : rs.Perm rs') :
    IsQuasiRegular M rs ↔ IsQuasiRegular M rs' :=
  ⟨fun h => h.of_perm hp, fun h => h.of_perm hp.symm⟩

/-- Over a local Noetherian ring, every reordering of a sequence in the maximal ideal that is
quasi-regular on a nonzero finite module is regular on it. -/
theorem IsQuasiRegular.isRegular_of_perm [IsLocalRing R] [IsNoetherianRing R] [Nontrivial M]
    [Module.Finite R M] {rs rs' : List R} (h : IsQuasiRegular M rs) (hp : rs.Perm rs')
    (mem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) : IsRegular M rs' :=
  IsRegular.of_isQuasiRegular_of_mem_maximalIdeal (fun r hr => mem r (hp.mem_iff.mpr hr))
    (h.of_perm hp)

end RingTheory.Sequence

end
