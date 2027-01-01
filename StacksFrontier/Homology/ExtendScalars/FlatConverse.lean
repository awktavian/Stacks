module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Basic
public import StacksFrontier.Homology.ExtendScalars.IndependentUniverses

/-!
# Left exactness of extension of scalars characterises flatness

Let `f : R →+* S` be a homomorphism of commutative rings in independent universes `u` and `v`,
and consider `ModuleCat.extendScalars f : ModuleCat.{w} R ⥤ ModuleCat.{max v w} S`.
`ModuleCat.extendScalars_preservesFiniteLimits_of_flat` says that this functor preserves finite
limits when `f` is flat, for every module universe `w`. This file proves the converse when `R` is
`w`-small, and shows that this smallness hypothesis cannot be removed.

## Main results

* `ModuleCat.extendScalars_preservesFiniteLimits_iff_flat` — if `R` is `w`-small, extension of
  scalars on `w`-small modules preserves finite limits if and only if `f` is flat. No
  faithfulness is needed for the converse.
* `ModuleCat.extendScalars_preservesFiniteLimits_and_faithful_iff_faithfullyFlat` — adding
  faithfulness of the functor characterises faithful flatness.
* `ModuleCat.exists_not_flat_preservesFiniteLimits_extendScalars` — without the smallness
  hypothesis the converse is false: over the dual numbers of a field that is not `w`-small, every
  `w`-small module is zero, so the base change along `ε ↦ 0` is exact on them, but it is not flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat

section Converse

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- If `R` is `w`-small and extension of scalars along `f : R →+* S` preserves finite limits of
`w`-small modules, then `f` is flat. -/
theorem flat_of_preservesFiniteLimits_extendScalars [Small.{w} R] (f : R →+* S)
    [PreservesFiniteLimits (extendScalars.{u, v, w} f)] : f.Flat := by
  algebraize [f]
  change Module.Flat R S
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap'.{w, u, v}]
  intro N N' _ _ _ _ g hg
  have hmono : Mono (ofHom g) := (mono_iff_injective _).mpr hg
  have hmap : Mono ((extendScalars.{u, v, w} f).map (ofHom g)) :=
    preserves_mono_of_preservesLimit (extendScalars.{u, v, w} f) (ofHom g)
  exact (mono_iff_injective _).mp hmap

/-- For a `w`-small source ring, extension of scalars preserves finite limits of `w`-small modules
if and only if the ring map is flat. -/
theorem extendScalars_preservesFiniteLimits_iff_flat [Small.{w} R] (f : R →+* S) :
    PreservesFiniteLimits (extendScalars.{u, v, w} f) ↔ f.Flat :=
  ⟨fun _ => flat_of_preservesFiniteLimits_extendScalars.{u, v, w} f,
    extendScalars_preservesFiniteLimits_of_flat.{u, v, w} f⟩

/-- For a `w`-small source ring, extension of scalars on `w`-small modules preserves finite limits
and is faithful if and only if the ring map is faithfully flat. -/
theorem extendScalars_preservesFiniteLimits_and_faithful_iff_faithfullyFlat [Small.{w} R]
    (f : R →+* S) :
    (PreservesFiniteLimits (extendScalars.{u, v, w} f) ∧
      (extendScalars.{u, v, w} f).Faithful) ↔ f.FaithfullyFlat := by
  constructor
  · rintro ⟨_, _⟩
    have hflat := flat_of_preservesFiniteLimits_extendScalars.{u, v, w} f
    algebraize [f]
    change Module.FaithfullyFlat R S
    refine { submodule_ne_top := fun m hm htop => ?_ }
    -- The residue field at `m`, shrunk to the module universe, is killed by the base change.
    let M : ModuleCat.{w} R := of R (Shrink.{w} (R ⧸ m))
    let e : M ≃ₗ[R] R ⧸ m := Shrink.linearEquiv R (R ⧸ m)
    have hzero : Subsingleton (TensorProduct R S (R ⧸ m)) := by
      have : Subsingleton (S ⧸ (m • (⊤ : Submodule R S))) :=
        Submodule.Quotient.subsingleton_iff.mpr htop
      exact (TensorProduct.tensorQuotEquivQuotSMul S m).toEquiv.subsingleton
    have hM : Subsingleton (TensorProduct R S M) :=
      (LinearEquiv.lTensor S e).toEquiv.subsingleton
    have hFM : IsZero ((extendScalars.{u, v, w} f).obj M) :=
      isZero_iff_subsingleton.mpr hM
    have hid : 𝟙 M = 0 := (extendScalars.{u, v, w} f).map_injective (hFM.eq_of_src _ _)
    have hMz : Subsingleton M := isZero_iff_subsingleton.mp ((IsZero.iff_id_eq_zero M).mpr hid)
    have : Subsingleton (R ⧸ m) := e.symm.toEquiv.subsingleton
    exact hm.ne_top (Ideal.Quotient.subsingleton_iff.mp this)
  · intro hf
    have : PreservesFiniteLimits (extendScalars.{u, v, w} f) :=
      extendScalars_preservesFiniteLimits_of_flat.{u, v, w} f hf.flat
    refine ⟨this, ⟨fun {X Y} g h hgh => ?_⟩⟩
    algebraize [f]
    apply hom_ext
    have hlt : LinearMap.lTensor S g.hom = LinearMap.lTensor S h.hom :=
      LinearMap.ext fun x => congrArg (fun k => k.hom x) hgh
    have hsub : LinearMap.lTensor S (g.hom - h.hom) = 0 :=
      (LinearMap.lTensor_sub (M := S) g.hom h.hom).trans (sub_eq_zero.mpr hlt)
    exact sub_eq_zero.mp ((Module.FaithfullyFlat.zero_iff_lTensor_zero R S _).mpr hsub)

end Converse

section Obstruction

/-- A module over the dual numbers of a field that is not `w`-small is zero as soon as it lives in
`Type w`: a nonzero vector would embed the field in the module. -/
theorem subsingleton_of_not_small_dualNumber {K : Type u} [Field K] (hK : ¬ Small.{w} K)
    (M : ModuleCat.{w} (DualNumber K)) : Subsingleton M := by
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine hK (small_of_injective (β := M) (f := fun a : K => (TrivSqZeroExt.inl a : DualNumber K) • m)
    fun a b hab => ?_)
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hz : (TrivSqZeroExt.inl (a - b) : DualNumber K) • m = 0 := by
    rw [TrivSqZeroExt.inl_sub, sub_smul]
    exact sub_eq_zero.mpr hab
  apply hm
  rw [← one_smul (DualNumber K) m, ← TrivSqZeroExt.inl_one, ← inv_mul_cancel₀ hsub,
    TrivSqZeroExt.inl_mul, mul_smul, hz, smul_zero]

/-- The augmentation `K[ε] → K`, `ε ↦ 0`, is not flat. -/
theorem not_flat_dualNumber_fst (K : Type u) [Field K] :
    ¬ (TrivSqZeroExt.fstHom K K K).toRingHom.Flat := by
  intro hf
  let _ : Algebra (DualNumber K) K := (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra
  have hflat : Module.Flat (DualNumber K) K := hf
  have hsmul : ∀ (r : DualNumber K) (x : K), r • x = r.fst * x := fun _ _ => rfl
  -- The relation `ε • 1 = 0` is not trivial: whatever `ε` annihilates acts as zero on `K`.
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := DualNumber K) (M := K) (ι := Unit) (f := fun _ => DualNumber.eps) (x := fun _ => 1)
    (by simp [hsmul])
  have hfst : ∀ j, (a () j).fst = 0 := fun j => by
    simpa using congrArg TrivSqZeroExt.snd (ha j)
  exact one_ne_zero ((hx ()).trans (Finset.sum_eq_zero fun j _ => by rw [hsmul, hfst, zero_mul]))

/-- Base change along the augmentation of the dual numbers of a field that is not `w`-small
preserves finite limits of `w`-small modules. -/
theorem preservesFiniteLimits_extendScalars_dualNumber_of_not_small {K : Type u} [Field K]
    (hK : ¬ Small.{w} K) :
    PreservesFiniteLimits
      (extendScalars.{u, u, w} (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  have hzero : ∀ M : ModuleCat.{w} (DualNumber K),
      IsZero ((extendScalars.{u, u, w} (TrivSqZeroExt.fstHom K K K).toRingHom).obj M) := fun M =>
    Functor.map_isZero _
      (isZero_iff_subsingleton.mpr (subsingleton_of_not_small_dualNumber hK M))
  exact ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} _ => ⟨{
    lift := fun _ => 0
    fac := fun _ j => (hzero (D.obj j)).eq_of_tgt _ _
    uniq := fun _ _ _ => (hzero c.pt).eq_of_tgt _ _ }⟩⟩⟩⟩

/-- A field in `Type (w + 1)` that is not `w`-small. -/
theorem exists_field_not_small : ∃ (K : Type (w + 1)) (_ : Field K), ¬ Small.{w} K := by
  refine ⟨FractionRing (MvPolynomial Cardinal.{w} ℚ), inferInstance, fun h => ?_⟩
  have hinj : Function.Injective fun c : Cardinal.{w} =>
      algebraMap (MvPolynomial Cardinal.{w} ℚ) (FractionRing (MvPolynomial Cardinal.{w} ℚ))
        (MvPolynomial.X c) :=
    (IsFractionRing.injective _ _).comp (MvPolynomial.X_injective)
  exact not_small_cardinal.{w, w} (small_of_injective hinj)

/-- The smallness hypothesis in `extendScalars_preservesFiniteLimits_iff_flat` is necessary: there
is a ring map that is not flat although extension of scalars along it preserves finite limits of
`w`-small modules. -/
theorem exists_not_flat_preservesFiniteLimits_extendScalars :
    ∃ (R S : Type (w + 1)) (_ : CommRing R) (_ : CommRing S) (f : R →+* S),
      PreservesFiniteLimits (extendScalars.{w + 1, w + 1, w} f) ∧ ¬ f.Flat := by
  obtain ⟨K, _, hK⟩ := exists_field_not_small.{w}
  exact ⟨DualNumber K, K, inferInstance, inferInstance, (TrivSqZeroExt.fstHom K K K).toRingHom,
    preservesFiniteLimits_extendScalars_dualNumber_of_not_small hK, not_flat_dualNumber_fst K⟩

end Obstruction

end ModuleCat

end
