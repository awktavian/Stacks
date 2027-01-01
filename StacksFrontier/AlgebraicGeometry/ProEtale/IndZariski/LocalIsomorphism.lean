module

public import StacksFrontier.RingTheory.LocalIso.IdentifiesLocalRings
public import Mathlib.RingTheory.LocalIso
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import StacksCore.Tactic.StacksAttribute

/-!
# Local isomorphisms and the identification of local rings

A ring map is a *local isomorphism* if, near each prime of its target, it induces an open
immersion on spectra. It *identifies local rings* if the induced map between the localizations
at every prime of the target and at its contraction is an isomorphism. For a local isomorphism
finitely many principal opens cover the target spectrum, and each of the corresponding
localizations is a principal localization of the source as well.

## Main results

* `AlgebraicGeometry.ProEtale.exists_fin_localization_away`: Tag 096J, a local isomorphism admits
  a finite cover by principal localizations which are principal localizations of the source, at
  arbitrary universes.
* `AlgebraicGeometry.ProEtale.isLocalIso_of_isOpenImmersion`: if `Spec(C) → Spec(A)` is an open
  immersion, then `C` is a local isomorphism over `A`.

## Implementation notes

A local isomorphism is Mathlib's `Algebra.IsLocalIso`, which asks for `B_g` to be a localization
`A_f`. That is a priori stronger than the open immersion of the source, since the image of
`Spec(B_g)` need not be a principal open of `Spec(A)`, but the two agree by
`Algebra.IsLocalIso.iff_exists_notMem_isOpenImmersion`. The step behind
`isLocalIso_of_isOpenImmersion` is the same: inside the image of an open immersion
`Spec(C) → Spec(A)` a principal open `D(f)` around a given point is the isomorphic image of
`D(f)` in `Spec(C)`, so `C_f ≅ A_f` over `A`.

In the finite cover, the equation saying that the chosen elements of the target generate the unit
ideal expresses that their principal opens cover the target spectrum. `IsLocalization.Away`
expresses that the canonical map from the source to each of these localizations is a localization
away from the corresponding source element, hence identifies the two principal localizations as
algebras over the source.

## References

* [Stacks Project, Tag 096E](https://stacks.math.columbia.edu/tag/096E)
* [Stacks Project, Tag 096J](https://stacks.math.columbia.edu/tag/096J)
-/

@[expose] public section

namespace AlgebraicGeometry.ProEtale

universe u v

/-- **Stacks 096J.** Let `A → B` be a local isomorphism. Then there exist `n ≥ 0`,
`g_1, …, g_n ∈ B` and `f_1, …, f_n ∈ A` such that `(g_1, …, g_n) = B` and `A_{f_i} ≅ B_{g_i}`,
the isomorphism being the canonical one: `B_{g_i}` is a localization of `A` away from `f_i`. -/
@[stacks 096J "local isomorphism is `Algebra.IsLocalIso`, which is 096E (1) by
  `Algebra.IsLocalIso.iff_exists_notMem_isOpenImmersion`; A_{f_i} ≅ B_{g_i} as A-algebras.
  Stated over semirings, with `A` and `B` in independent universes."]
theorem exists_fin_localization_away
    (A : Type u) (B : Type v) [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Algebra.IsLocalIso A B] :
    ∃ (n : ℕ) (g : Fin n → B) (f : Fin n → A),
      Ideal.span (Set.range g) = ⊤ ∧
        ∀ i, IsLocalization.Away (f i) (Localization.Away (g i)) := by
  classical
  obtain ⟨t, ht, hspan⟩ := (Ideal.span_eq_top_iff_finite _).mp
    (Algebra.IsLocalIso.span_isStandardOpenImmersion_eq_top A B)
  let g : Fin t.card → B := fun j => (t.equivFin.symm j).val
  have hspan' : Ideal.span (Set.range g) = ⊤ := by
    change Ideal.span (Set.range ((Subtype.val : t → B) ∘ t.equivFin.symm)) = ⊤
    simpa [Set.range_comp] using hspan
  have hexists (j : Fin t.card) : ∃ f : A, IsLocalization.Away f (Localization.Away (g j)) := by
    let : Algebra.IsStandardOpenImmersion A (Localization.Away (g j)) := ht (by simp [g])
    exact Algebra.IsStandardOpenImmersion.exists_away A (Localization.Away (g j))
  exact ⟨t.card, g, fun j => Classical.choose (hexists j), hspan',
    fun j => Classical.choose_spec (hexists j)⟩

open CategoryTheory

/-- If `Spec(C) → Spec(A)` is an open immersion, then every prime `𝔮` of `C` avoids the image of
some `f ∈ A` such that `C_f` is a localization of `A` away from `f`. -/
theorem exists_isLocalization_away_of_isOpenImmersion {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))))
    (q : Ideal C) [q.IsPrime] :
    ∃ f : A, algebraMap A C f ∉ q ∧
      IsLocalization.Away f (Localization.Away (algebraMap A C f)) := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap A C))
  have hrange : Set.range φ = Set.range (PrimeSpectrum.comap (algebraMap A C)) := rfl
  let x : PrimeSpectrum C := ⟨q, inferInstance⟩
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self x) (hrange ▸ φ.isOpenEmbedding.isOpen_range)
  have hfq : algebraMap A C f ∉ q := hxf
  refine ⟨f, hfq, ?_⟩
  let L := Localization.Away (algebraMap A C f)
  have hL : Set.range (PrimeSpectrum.comap (algebraMap A L)) =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
    ext p
    constructor
    · rintro ⟨Q, rfl⟩
      change f ∉ Q.asIdeal.comap (algebraMap A L)
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A C L]
      exact fun hmem => Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit (algebraMap A C f)))
    · intro hp
      obtain ⟨P, rfl⟩ := hfU hp
      have hP : P ∈ (PrimeSpectrum.basicOpen (algebraMap A C f) : Set (PrimeSpectrum C)) := hp
      rw [← PrimeSpectrum.localization_away_comap_range L] at hP
      obtain ⟨Q, rfl⟩ := hP
      refine ⟨Q, ?_⟩
      rw [IsScalarTower.algebraMap_eq A C L, PrimeSpectrum.comap_comp_apply]
  have hφL : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A L))) := by
    rw [IsScalarTower.algebraMap_eq A C L, CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  let e := IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap A L)))
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))))
    (hL.trans (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm)
  let ρ := Spec.preimage e.hom
  let ρ' := Spec.preimage e.inv
  have h₁ : ρ ≫ ρ' = 𝟙 _ := Spec.map_injective (by simp [ρ, ρ'])
  have h₂ : ρ' ≫ ρ = 𝟙 _ := Spec.map_injective (by simp [ρ, ρ'])
  have hcomm : CommRingCat.ofHom (algebraMap A (Localization.Away f)) ≫ ρ =
      CommRingCat.ofHom (algebraMap A L) :=
    Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage]
      exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)
  let eRing : Localization.Away f ≃+* L :=
    RingEquiv.ofRingHom ρ.hom ρ'.hom
      (by rw [← CommRingCat.hom_comp, h₂, CommRingCat.hom_id])
      (by rw [← CommRingCat.hom_comp, h₁, CommRingCat.hom_id])
  let eAlg : Localization.Away f ≃ₐ[A] L := AlgEquiv.ofRingEquiv (f := eRing)
    (fun a => congrArg (fun φ => φ.hom a) hcomm)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f) eAlg

/-- If `Spec(C) → Spec(A)` is an open immersion, then `A → C` is a local isomorphism in the sense
of Mathlib's `Algebra.IsLocalIso`. -/
theorem isLocalIso_of_isOpenImmersion {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C)))) :
    Algebra.IsLocalIso A C where
  exists_notMem_isStandardOpenImmersion q _ := by
    obtain ⟨f, hf, hloc⟩ := exists_isLocalization_away_of_isOpenImmersion h q
    exact ⟨_, hf, ⟨f, hloc⟩⟩

end AlgebraicGeometry.ProEtale

end
