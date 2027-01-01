module

public import StacksFrontier.RingTheory.Koszul.Quasiregular
public import StacksFrontier.RingTheory.Sequence.QuasiRegular.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import StacksCore.Tactic.StacksAttribute

/-!
# Quasi-regular sequences against regular sequences

Let `R` be a commutative ring, `M` an `R`-module and `rs` a finite sequence in `R`. This file
records the sharp relation between `RingTheory.Sequence.IsQuasiRegular M rs` and regularity.

## Main results

* `RingTheory.Sequence.isQuasiRegular_iff_injective`: since the canonical map is always
  surjective, `rs` is `M`-quasi-regular if and only if the canonical map is injective.
* `RingTheory.Sequence.IsWeaklyRegular.isQuasiRegular`: a weakly regular sequence is
  quasi-regular. The clause `M/JM ≠ 0` of `IsRegular` is not needed.
* `RingTheory.Sequence.isQuasiRegular_singleton_iff`: one element `f` is `M`-quasi-regular if and
  only if `f^n m = f^(n+1) m'` forces `m ∈ fM`.
* `RingTheory.Sequence.exists_isLocalRing_isQuasiRegular_not_isWeaklyRegular`: the converse
  fails over a local ring that is not Noetherian, even for one element generating the maximal
  ideal. So `[IsNoetherianRing R]` cannot be dropped from
  `RingTheory.Sequence.IsRegular.of_isQuasiRegular_of_mem_maximalIdeal`.

## The counterexample

The ring is the square-zero extension `ℤ_[2] ⊕ E` with `E = ℚ_[2]/ℤ_[2]`, and the element is
`(2, 0)`. Multiplication by `2` is surjective on `E`, so `E` lies in every power of the ideal
`(2, 0)` and is invisible to the associated graded ring, which is that of `ℤ_[2]`. But `E` has
`2`-torsion, the class of `1/2`, so `(2, 0)` is a zero divisor.

## References

* [Stacks Project, Tag 061P](https://stacks.math.columbia.edu/tag/061P)
* [Stacks Project, Tag 061M](https://stacks.math.columbia.edu/tag/061M)
* [Stacks Project, Tag 061T](https://stacks.math.columbia.edu/tag/061T)
-/

@[expose] public section

namespace RingTheory.Sequence

section General

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A sequence is `M`-quasi-regular if and only if the canonical map of tag 061N is injective,
that map being always surjective. -/
theorem isQuasiRegular_iff_injective (rs : List R) :
    IsQuasiRegular M rs ↔
      Function.Injective (quasiRegularCanonicalMap (M := M) fun i : Fin rs.length => rs[i]) :=
  ⟨fun h => h.injective, fun h => ⟨h, quasiRegularCanonicalMap_surjective _⟩⟩

/-- A weakly `M`-regular sequence is `M`-quasi-regular. This is Stacks 061M without the clause
`M/JM ≠ 0`, through the vanishing of Koszul homology. -/
theorem IsWeaklyRegular.isQuasiRegular {rs : List R} (h : IsWeaklyRegular M rs) :
    IsQuasiRegular M rs := by
  rw [← List.ofFn_get rs] at h ⊢
  exact Koszul.isQuasiRegular_of_isH1RegularOn
    (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 h 1 one_ne_zero)

/-- **One element.** The element `f` is `M`-quasi-regular if and only if every relation
`f^n m = f^(n+1) m'` forces `m ∈ fM`. -/
theorem isQuasiRegular_singleton_iff (f : R) :
    IsQuasiRegular M [f] ↔
      ∀ (n : ℕ) (m m' : M), f ^ n • m = f ^ (n + 1) • m' → ∃ m'' : M, m = f • m'' := by
  classical
  have hJ : Jid (fun i : Fin [f].length => [f][i]) = Ideal.span {f} := by
    unfold Jid
    congr 1
    ext x
    simp [eq_comm]
  have hpow (n : ℕ) (x : M) : x ∈ JpowM M (fun i : Fin [f].length => [f][i]) n ↔
      ∃ y, f ^ n • y = x := by
    rw [JpowM, hJ, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hone (x : M) : x ∈ Jid (fun i : Fin [f].length => [f][i]) • (⊤ : Submodule R M) ↔
      ∃ y, f • y = x := by
    rw [hJ, Submodule.ideal_span_singleton_smul]
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hfpow (e : Fin [f].length →₀ ℕ) :
      fpow (fun i : Fin [f].length => [f][i]) e = f ^ qrMdeg e := by
    simp [fpow, qrMdeg]
  rw [isQuasiRegular_iff_injective]
  constructor
  · intro hinj n m m' h
    let e : Fin [f].length →₀ ℕ := Finsupp.single ⟨0, by simp⟩ n
    have he : qrMdeg e = n := by simp [qrMdeg, e]
    obtain ⟨y, hy⟩ := (hone m).mp
      (mem_of_sum_fpow_smul_mem hinj n {e} (fun _ => m) (by simpa using he)
        (by
          rw [Finset.sum_singleton, hfpow, he]
          exact (hpow _ _).mpr ⟨m', h.symm⟩) e (Finset.mem_singleton_self e))
    exact ⟨y, hy.symm⟩
  · intro H
    refine injective_of_mem_of_sum_fpow_smul_mem fun n S s hdeg hrel e he => ?_
    have hS : S = {e} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' => Finsupp.ext fun i => ?_⟩
      have h : qrMdeg e' = qrMdeg e := (hdeg e' he').trans (hdeg e he).symm
      have hval (d : Fin [f].length →₀ ℕ) : qrMdeg d = d i := by
        have : Subsingleton (Fin [f].length) := inferInstanceAs (Subsingleton (Fin 1))
        exact Fintype.sum_subsingleton _ i
      rwa [hval, hval] at h
    rw [hS, Finset.sum_singleton, hfpow, hdeg e he] at hrel
    obtain ⟨m', hm'⟩ := (hpow _ _).mp hrel
    obtain ⟨y, hy⟩ := H n (s e) m' hm'.symm
    exact (hone _).mpr ⟨y, hy.symm⟩

end General

/-! ### The square-zero extension by a divisible module -/

section SquareZero

variable {A : Type*} [CommRing A] {E : Type*} [AddCommGroup E] [Module A E] [Module Aᵐᵒᵖ E]
  [IsCentralScalar A E]

/-- In the square-zero extension `A ⊕ E`, a nonzerodivisor `a` of `A` acting surjectively on `E`
is a quasi-regular sequence. -/
theorem isQuasiRegular_singleton_inl {a : A} (ha : IsSMulRegular A a)
    (hdiv : ∀ e : E, ∃ e' : E, a • e' = e) :
    IsQuasiRegular (TrivSqZeroExt A E) [(TrivSqZeroExt.inl a : TrivSqZeroExt A E)] := by
  rw [isQuasiRegular_singleton_iff]
  intro n m m' h
  obtain ⟨e', he'⟩ := hdiv m.snd
  have h1 := congrArg TrivSqZeroExt.fst h
  simp only [smul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
    TrivSqZeroExt.fst_inl] at h1
  have h2 : m.fst = a * m'.fst := ha.pow n (by
    simp only [smul_eq_mul]
    rw [h1, pow_succ, mul_assoc])
  refine ⟨TrivSqZeroExt.inl m'.fst + TrivSqZeroExt.inr e', TrivSqZeroExt.ext ?_ ?_⟩
  · simp [h2]
  · simp [he']

/-- In the square-zero extension `A ⊕ E`, an element `a` of `A` killing a nonzero element of `E`
is not a weakly regular sequence. -/
theorem not_isWeaklyRegular_singleton_inl {a : A} {e : E} (he : e ≠ 0) (hae : a • e = 0) :
    ¬ IsWeaklyRegular (TrivSqZeroExt A E) [(TrivSqZeroExt.inl a : TrivSqZeroExt A E)] := by
  rw [isWeaklyRegular_singleton_iff]
  intro h
  refine he (TrivSqZeroExt.inr_injective (R := A) (h ?_))
  simp [TrivSqZeroExt.inl_mul_inr, hae]

end SquareZero

/-- **The converse of "regular implies quasi-regular" fails over a non-Noetherian local ring**
(Stacks 061T). There is a local ring `R`, necessarily not Noetherian, and an element `f`
generating the maximal ideal of `R` which is a quasi-regular sequence but not a weakly regular
one, hence not a regular one. -/
@[stacks 061T "a counterexample of length one"]
theorem exists_isLocalRing_isQuasiRegular_not_isWeaklyRegular :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : R),
      Ideal.span {f} = IsLocalRing.maximalIdeal R ∧ IsQuasiRegular R [f] ∧
        ¬ IsWeaklyRegular R [f] ∧ ¬ IsNoetherianRing R := by
  let L : Submodule ℤ_[2] ℚ_[2] := LinearMap.range (Algebra.linearMap ℤ_[2] ℚ_[2])
  let E := ℚ_[2] ⧸ L
  let _ : Module ℤ_[2]ᵐᵒᵖ E :=
    Module.compHom E ((RingHom.id ℤ_[2]).fromOpposite fun x y => mul_comm x y)
  have : IsCentralScalar ℤ_[2] E := ⟨fun _ _ => rfl⟩
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have h2' : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  have hsmul (x : ℚ_[2]) : (2 : ℤ_[2]) • x = 2 * x := by
    rw [Algebra.smul_def, map_ofNat]
  have hdiv : ∀ e : E, ∃ e' : E, (2 : ℤ_[2]) • e' = e := by
    intro e
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L e
    refine ⟨Submodule.Quotient.mk (x / 2), ?_⟩
    rw [← Submodule.Quotient.mk_smul, hsmul, mul_div_cancel₀ x h2]
  have hspan : IsLocalRing.maximalIdeal ℤ_[2] = Ideal.span {2} := by
    simpa using PadicInt.maximalIdeal_eq_span_p (p := 2)
  -- The class of `1/2` is a nonzero element of `E` killed by `2`.
  have hne : (Submodule.Quotient.mk (1 / 2 : ℚ_[2]) : E) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨z, hz⟩
    have hz' : (2 : ℤ_[2]) * z = 1 := by
      apply IsFractionRing.injective ℤ_[2] ℚ_[2]
      rw [map_mul, map_ofNat, map_one, ← Algebra.linearMap_apply, hz]
      field_simp
    have hmem : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
      hspan ▸ Ideal.mem_span_singleton_self _
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem (IsUnit.of_mul_eq_one z hz')
  have hkill : (2 : ℤ_[2]) • (Submodule.Quotient.mk (1 / 2 : ℚ_[2]) : E) = 0 := by
    rw [← Submodule.Quotient.mk_smul, hsmul, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by rw [Algebra.linearMap_apply, map_one]; field_simp⟩
  have hloc : IsLocalRing (TrivSqZeroExt ℤ_[2] E) :=
    IsLocalRing.of_nonunits_add fun x y hx hy => by
      rw [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx hy ⊢
      exact IsLocalRing.nonunits_add hx hy
  have hmax : Ideal.span {(TrivSqZeroExt.inl 2 : TrivSqZeroExt ℤ_[2] E)} =
      IsLocalRing.maximalIdeal (TrivSqZeroExt ℤ_[2] E) := by
    ext x
    rw [Ideal.mem_span_singleton', IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      TrivSqZeroExt.isUnit_iff_isUnit_fst, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      hspan, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.fst, by simp⟩
    · rintro ⟨c, hc⟩
      obtain ⟨e', he'⟩ := hdiv x.snd
      refine ⟨TrivSqZeroExt.inl c + TrivSqZeroExt.inr e', TrivSqZeroExt.ext ?_ ?_⟩
      · simpa using hc
      · rw [mul_comm, mul_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.inl_mul_inl,
          TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        exact he'
  have hq : IsQuasiRegular (TrivSqZeroExt ℤ_[2] E)
      [(TrivSqZeroExt.inl 2 : TrivSqZeroExt ℤ_[2] E)] :=
    isQuasiRegular_singleton_inl (IsSMulRegular.of_ne_zero h2') hdiv
  have hnw := not_isWeaklyRegular_singleton_inl (A := ℤ_[2]) hne hkill
  refine ⟨TrivSqZeroExt ℤ_[2] E, inferInstance, hloc, TrivSqZeroExt.inl 2, hmax, hq, hnw,
    fun hN => hnw ?_⟩
  -- Over a Noetherian local ring, quasi-regular sequences in the maximal ideal are regular.
  exact (IsRegular.of_isQuasiRegular_of_mem_maximalIdeal (fun r hr => by
    rw [List.mem_singleton.mp hr, ← hmax]
    exact Ideal.mem_span_singleton_self _) hq).toIsWeaklyRegular

end RingTheory.Sequence

end
