module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The height of a prime extended to the polynomial ring

For a prime `q` of a commutative ring `R` the extension `q · R[X]` is prime and
`height q ≤ height (q · R[X])`. Over a Noetherian ring this is an equality
(`Stacks.GradedLaurent.height_map_C_of_isPrime`). Over an arbitrary ring it is not: this file
gives a domain of dimension one whose maximal ideal has height `1` and extends to a prime of
height exactly `2`.

## Main results

* `Stacks.PolynomialHeight.height_le_height_map_C`: `height q ≤ height (q · R[X])` for every prime
  `q` of every commutative ring.
* `Stacks.PolynomialHeight.exists_height_map_C_ne`: the inequality can be strict, with heights
  `1` and `2`. So the Noetherian hypothesis cannot be dropped from `height_map_C_of_isPrime`.

## The counterexample

Let `K / k` be a field extension and `t ∈ K` transcendental over `k`. Let
`R = k + Y · K⟦Y⟧ ⊆ K⟦Y⟧` and `𝔪 = Y · K⟦Y⟧`. If `a ≠ 0` lies in a prime `p` of `R` then `a`
divides `g^(n+1)` in `R` for every `g ∈ 𝔪`, where `n` is the order of `a`; so `𝔪 ⊆ p` and
`height 𝔪 = 1`. In `R[X]` the kernel of evaluation at `t`, as a map to `K⟦Y⟧`, lies strictly
between `0` and `𝔪[X]`: it contains `Y X - tY` but not `Y`, and it lies in `𝔪[X]` because `t` is
transcendental over `k = R/𝔪`. The bound `dim R[X] ≤ 2 dim R + 1` gives `height 𝔪[X] ≤ 2`.
-/

@[expose] public noncomputable section

open Polynomial

namespace Stacks.PolynomialHeight

/-- The height of a prime does not drop on extension to the polynomial ring. -/
theorem height_le_height_map_C {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime] :
    q.height ≤ (q.map (C : R →+* R[X])).height := by
  let φ : PrimeSpectrum R → PrimeSpectrum R[X] := fun p =>
    ⟨p.asIdeal.map C, Ideal.isPrime_map_C_of_isPrime⟩
  have hle (a b : PrimeSpectrum R) : φ a ≤ φ b ↔ a ≤ b := by
    refine ⟨fun h x hx => ?_, fun h => Ideal.map_mono h⟩
    have := Ideal.mem_map_C_iff.mp (h (Ideal.mem_map_of_mem C hx)) 0
    simpa using this
  have hφ : StrictMono φ := fun a b h =>
    lt_of_le_not_ge ((hle a b).mpr h.le) fun h' => h.not_ge ((hle b a).mp h')
  have h := Order.height_le_height_apply_of_strictMono φ hφ ⟨q, inferInstance⟩
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h

section Construction

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The ring `k + Y · K⟦Y⟧` of power series over `K` with constant coefficient in `k`. -/
abbrev constRing : Subring (PowerSeries K) :=
  (algebraMap k K).range.comap (PowerSeries.constantCoeff (R := K))

/-- The ideal `Y · K⟦Y⟧` of `constRing k K`, the series with constant coefficient zero. -/
def constIdeal : Ideal (constRing k K) :=
  RingHom.ker ((PowerSeries.constantCoeff (R := K)).comp (constRing k K).subtype)

instance : (constIdeal k K).IsPrime := RingHom.ker_isPrime _

variable {k K}

theorem mem_constIdeal {a : constRing k K} :
    a ∈ constIdeal k K ↔ PowerSeries.constantCoeff (a : PowerSeries K) = 0 :=
  Iff.rfl

/-- A series with constant coefficient zero, as an element of `constRing k K`. -/
def ofConstZero (a : PowerSeries K) (ha : PowerSeries.constantCoeff a = 0) : constRing k K :=
  ⟨a, 0, by rw [map_zero, ha]⟩

/-- Every nonzero prime of `k + Y · K⟦Y⟧` contains `Y · K⟦Y⟧`. -/
theorem constIdeal_le_of_ne_bot {p : Ideal (constRing k K)} [p.IsPrime] (hp : p ≠ ⊥) :
    constIdeal k K ≤ p := by
  obtain ⟨a, hap, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have ha' : (a : PowerSeries K) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha'
    (PowerSeries.X_prime (R := K)).irreducible
  intro g hg
  obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.mpr (mem_constIdeal.mp hg)
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance (n + 1) ?_
  have hz : PowerSeries.constantCoeff
      ((u : PowerSeries K) * (PowerSeries.X * h ^ (n + 1))) = 0 := by simp
  have : g ^ (n + 1) = a * ofConstZero _ hz := by
    refine Subtype.ext ?_
    change (g : PowerSeries K) ^ (n + 1) =
      (a : PowerSeries K) * ((u : PowerSeries K) * (PowerSeries.X * h ^ (n + 1)))
    rw [hh, ← mul_assoc, hu]
    ring
  rw [this]
  exact p.mul_mem_right _ hap

/-- The element `Y` of `k + Y · K⟦Y⟧`. -/
def constY : constRing k K := ofConstZero PowerSeries.X (by simp)

theorem constY_mem : (constY : constRing k K) ∈ constIdeal k K := by
  simp [mem_constIdeal, constY, ofConstZero]

theorem constY_ne_zero : (constY : constRing k K) ≠ 0 := fun h =>
  PowerSeries.X_ne_zero (R := K) (congrArg Subtype.val h)

theorem height_constIdeal : (constIdeal k K).height = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, Ideal.height_le_iff]
    intro q hq hlt
    have : q = ⊥ := by
      by_contra h
      exact hlt.not_ge (constIdeal_le_of_ne_bot h)
    rw [this, Ideal.height_bot]
    norm_num
  · have hlt : (⊥ : Ideal (constRing k K)) < constIdeal k K :=
      bot_lt_iff_ne_bot.mpr fun h => constY_ne_zero (h ▸ constY_mem (k := k) (K := K))
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hlt

/-- `k + Y · K⟦Y⟧` has dimension at most one. -/
theorem ringKrullDim_constRing_le : ringKrullDim (constRing k K) ≤ 1 := by
  have hmax : ∀ p : Ideal (constRing k K), p.IsPrime → constIdeal k K ≤ p →
      p ≤ constIdeal k K := by
    intro p hp hle a hap
    rw [mem_constIdeal]
    by_contra hne
    -- The inverse of the constant coefficient lies in `k`, and `a` is `c` modulo `Y · K⟦Y⟧`.
    obtain ⟨c, hc⟩ := a.2
    have hc0 : c ≠ 0 := fun h => hne (by rw [← hc, h, map_zero])
    let b : constRing k K := ⟨PowerSeries.C (algebraMap k K c⁻¹), c⁻¹, by simp⟩
    refine hp.ne_top ((Ideal.eq_top_iff_one p).mpr ?_)
    have h1 : 1 - b * a ∈ constIdeal k K := by
      rw [mem_constIdeal]
      change PowerSeries.constantCoeff
        (1 - PowerSeries.C (algebraMap k K c⁻¹) * (a : PowerSeries K)) = 0
      rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, ← hc, ← map_mul,
        inv_mul_cancel₀ hc0, map_one, sub_self]
    simpa using p.add_mem (hle h1) (p.mul_mem_left b hap)
  rw [ringKrullDim_le_iff_height_le]
  intro p hp
  by_cases h : p = ⊥
  · rw [h, Ideal.height_bot]
    exact_mod_cast zero_le_one
  · have hle := constIdeal_le_of_ne_bot h
    rw [le_antisymm (hmax p hp hle) hle, height_constIdeal]
    rfl

/-- Evaluation at `t ∈ K`, as a map from `(k + Y · K⟦Y⟧)[X]` to `K⟦Y⟧`. -/
def evalConst (t : K) : (constRing k K)[X] →+* PowerSeries K :=
  eval₂RingHom (constRing k K).subtype (PowerSeries.C t)

/-- If `t` is transcendental over `k`, a polynomial over `k + Y · K⟦Y⟧` vanishing at `t` has all
its coefficients in `Y · K⟦Y⟧`. -/
theorem ker_evalConst_le {t : K} (ht : Transcendental k t) :
    RingHom.ker (evalConst (k := k) t) ≤ (constIdeal k K).map C := by
  intro f hf
  choose ρ hρ using fun a : constRing k K => a.2
  have hf0 : PowerSeries.constantCoeff (evalConst (k := k) t f) = 0 := by
    rw [RingHom.mem_ker.mp hf, map_zero]
  let g : k[X] := ∑ i ∈ f.support, monomial i (ρ (f.coeff i))
  have hg : aeval t g = 0 := by
    rw [← hf0, evalConst, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, map_mul, map_pow, PowerSeries.constantCoeff_C]
    exact congrArg (· * t ^ i) (hρ _)
  have hg0 : g = 0 := by
    by_contra h
    exact ht ⟨g, h, hg⟩
  rw [Ideal.mem_map_C_iff]
  intro i
  rw [mem_constIdeal, ← show _ = PowerSeries.constantCoeff _ from hρ (f.coeff i)]
  by_cases hi : i ∈ f.support
  · have := congrArg (fun p : k[X] => p.coeff i) hg0
    simp only [g, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hi, ite_true,
      coeff_zero] at this
    rw [this, map_zero]
  · have h0 : f.coeff i = 0 := notMem_support_iff.mp hi
    exact (hρ _).trans (by rw [h0]; simp)

/-- The extension of `Y · K⟦Y⟧` to `(k + Y · K⟦Y⟧)[X]` has height exactly two when `K` is
transcendental over `k`. -/
theorem height_map_C_constIdeal {t : K} (ht : Transcendental k t) :
    ((constIdeal k K).map (C : constRing k K →+* (constRing k K)[X])).height = 2 := by
  have hP : ((constIdeal k K).map (C : constRing k K →+* (constRing k K)[X])).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  refine le_antisymm ?_ ?_
  · -- `𝔪[X]` is strictly below the kernel of the constant coefficient modulo `𝔪`.
    let M : Ideal (constRing k K)[X] := (constIdeal k K).comap constantCoeff
    have hM : M.IsPrime := Ideal.comap_isPrime _ _
    have hlt : (constIdeal k K).map C < M := by
      refine lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) fun h => ?_
      · simpa [M] using ha
      · have hX : (X : (constRing k K)[X]) ∈ (constIdeal k K).map C := by
          rw [h]; simp [M]
        have h1 := Ideal.mem_map_C_iff.mp hX 1
        rw [coeff_X_one] at h1
        exact (Ideal.ne_top_iff_one _).mp (inferInstance : (constIdeal k K).IsPrime).ne_top h1
    have h1 : (M.height : WithBot ℕ∞) ≤ 3 := by
      refine Ideal.height_le_ringKrullDim_of_isPrime.trans (Polynomial.ringKrullDim_le.trans ?_)
      calc 2 * ringKrullDim (constRing k K) + 1 ≤ 2 * 1 + 1 := by
            gcongr
            exact ringKrullDim_constRing_le
        _ = 3 := by norm_num
    have h2 : M.height ≤ 3 := WithBot.coe_le_coe.mp h1
    have h3 := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans h2
    have h4 : ((constIdeal k K).map (C : constRing k K →+* (constRing k K)[X])).height + 1 ≤
        2 + 1 := h3.trans (by norm_num)
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h4
  · let Q : Ideal (constRing k K)[X] := RingHom.ker (evalConst (k := k) t)
    have hQ : Q.IsPrime := RingHom.ker_isPrime _
    -- `Y X - tY` is a nonzero element of `Q`.
    have hbot : ⊥ < Q := by
      refine bot_lt_iff_ne_bot.mpr fun h => ?_
      let b : constRing k K := ofConstZero (PowerSeries.C t * PowerSeries.X) (by simp)
      have hmem : C constY * X - C b ∈ Q := by
        rw [RingHom.mem_ker, evalConst, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C,
          eval₂_X]
        change PowerSeries.X * PowerSeries.C t - PowerSeries.C t * PowerSeries.X = 0
        ring
      rw [h, Ideal.mem_bot] at hmem
      have := congrArg (fun p : (constRing k K)[X] => p.coeff 1) hmem
      exact constY_ne_zero (by simpa [coeff_C] using this)
    -- `Y` lies in `𝔪[X]` but not in `Q`.
    have hlt : Q < (constIdeal k K).map C := by
      refine lt_of_le_of_ne (ker_evalConst_le ht) fun h => ?_
      have hY : C constY ∈ Q := by
        rw [h]; exact Ideal.mem_map_of_mem C constY_mem
      rw [RingHom.mem_ker, evalConst, coe_eval₂RingHom, eval₂_C] at hY
      exact PowerSeries.X_ne_zero (R := K) hY
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Ideal.height_bot, zero_add] at h1
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ Q.height + 1 := by gcongr
      _ ≤ _ := h2

end Construction

/-- **Extension to the polynomial ring can raise the height of a prime.** There are a domain `R`
and a prime `q` of `R` with `height q = 1` and `height (q · R[X]) = 2`. -/
theorem exists_height_map_C_ne :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (q : Ideal R), q.IsPrime ∧
      q.height = 1 ∧ (q.map (C : R →+* R[X])).height = 2 :=
  ⟨constRing (ZMod 2) (RatFunc (ZMod 2)), inferInstance, inferInstance, constIdeal (ZMod 2) (RatFunc (ZMod 2)),
    inferInstance, height_constIdeal, height_map_C_constIdeal RatFunc.transcendental_X⟩

end Stacks.PolynomialHeight

end
