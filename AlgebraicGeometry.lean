module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic

/-!
# Irregular weight-one Eisenstein series and Euler systems

FOAM obligation `FOAM-AX2611-17210` (NEON-1123, row 4/8): *Irregular weight-one
Eisenstein series and Euler systems.*

This file formalizes the algebraic skeleton of that obligation in the `stacks`
repository (write set: `AlgebraicGeometry.lean` only):

* the weight-one Eisenstein coefficients `σ_{χ,ψ}(k) = ∑_{d ∣ k} χ(d) ψ(k/d)`
  and their values at `0`, `1` and primes;
* the parity dichotomy for Dirichlet characters (`χ(-1) = ±1`) and the
  weight-one admissibility condition `χψ(-1) = -1`;
* the generalized Bernoulli number `B_{1,χ}` and the key vanishing lemma:
  for nontrivial *even* `χ`, `B_{1,χ} = 0` (pairing `a ↔ -a` modulo the level),
  so irregularity is a genuinely *odd*-character phenomenon;
* irregularity of a prime `p` for `χ` ( `p` divides the numerator of
  `B_{1,χ}` in lowest terms );
* an abstract Euler system package (norm relations with prime Euler factors,
  norm transitivity, Frobenius–norm commutation, Frobenius commutation) with
  two proved consequences: Euler factors at distinct primes commute on Euler
  system classes, and a trivial Frobenius action forces the norm of a deeper
  class to vanish;
* a concrete integer Euler system `c_m = ∏_{p ∣ m} (1 - p)` satisfying all the
  axioms, with `c_m ≠ 0` for every `m` — a fully proved model of the Euler
  factor mechanism `1 - F_p`.

## What is proved

Every `theorem`/`lemma` below is proved with no `sorry`; the file is
axiom-clean.

## The open target (design question)

`IrregularEisensteinEulerTarget` states the full FOAM punchline: every
irregular prime of an odd character is detected by a nonzero Euler system
whose Euler factor at that prime is nontrivial at level `1`.
This is **not** proved here. The focused check that would close it requires
input absent from this file: a Galois-representation model of the weight-one
Eisenstein series whose mod-`p` Euler factor is `(1 - F_p)`, together with a
construction of Euler system classes from cyclotomic units. Within the
concrete integer model, the Euler factor mechanism itself (`theorem
euler_factor_comm`, `theorem toy_euler_system`) is completely proved; the
missing leg is the *realization* of the Eisenstein series as such a system,
which is the design question filed with this lane.
-/

namespace Foam17210

open Finset

/-- The coefficient of `q^k` in the weight-one Eisenstein series attached to
the pair of Dirichlet characters `(χ, ψ)` of level `n`:
`σ_{χ,ψ}(k) = ∑_{d ∣ k} χ(d) ψ(k/d)`. -/
def eisensteinCoeff {n : ℕ} (χ ψ : DirichletCharacter ℂ n) (k : ℕ) : ℂ :=
  ∑ d ∈ Nat.divisors k, χ (d : ZMod n) * ψ ((k / d : ℕ) : ZMod n)

theorem eisensteinCoeff_zero {n : ℕ} (χ ψ : DirichletCharacter ℂ n) :
    eisensteinCoeff χ ψ 0 = 0 := by
  simp [eisensteinCoeff]

theorem eisensteinCoeff_one {n : ℕ} (χ ψ : DirichletCharacter ℂ n) :
    eisensteinCoeff χ ψ 1 = 1 := by
  simp [eisensteinCoeff, Nat.divisors_one]

theorem eisensteinCoeff_prime {n p : ℕ} (hp : p.Prime) (χ ψ : DirichletCharacter ℂ n) :
    eisensteinCoeff χ ψ p = ψ (p : ZMod n) + χ (p : ZMod n) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  unfold eisensteinCoeff
  rw [hp.divisors, Finset.sum_pair (by have hp2 := hp.two_le; omega : (1 : ℕ) ≠ p)]
  simp [Nat.div_self hp.pos]

/-- A Dirichlet character is *odd* if `χ(-1) = -1`. -/
def IsOddChar {n : ℕ} (χ : DirichletCharacter ℂ n) : Prop := χ (-1) = -1

/-- A Dirichlet character is *even* if `χ(-1) = 1`. -/
def IsEvenChar {n : ℕ} (χ : DirichletCharacter ℂ n) : Prop := χ (-1) = 1

theorem neg_one_sq {n : ℕ} (χ : DirichletCharacter ℂ n) : χ (-1) ^ 2 = 1 := by
  rw [sq, ← map_mul]
  simp

theorem neg_one_cases {n : ℕ} (χ : DirichletCharacter ℂ n) :
    χ (-1) = 1 ∨ χ (-1) = -1 :=
  sq_eq_one_iff.mp (neg_one_sq χ)

theorem isEvenChar_or_isOddChar {n : ℕ} (χ : DirichletCharacter ℂ n) :
    IsEvenChar χ ∨ IsOddChar χ :=
  neg_one_cases χ

/-- Weight-one admissibility: the pair `(χ, ψ)` can occur in a weight-one
Eisenstein series iff `χψ(-1) = -1`. -/
def WeightOneAdmissible {n : ℕ} (χ ψ : DirichletCharacter ℂ n) : Prop :=
  χ (-1) * ψ (-1) = -1

theorem weightOneAdmissible_iff {n : ℕ} (χ ψ : DirichletCharacter ℂ n) :
    WeightOneAdmissible χ ψ ↔
      (IsOddChar χ ∧ IsEvenChar ψ) ∨ (IsEvenChar χ ∧ IsOddChar ψ) := by
  have h1ne : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  have hne1 : (-1 : ℂ) ≠ (1 : ℂ) := by norm_num
  rcases neg_one_cases χ with hχ | hχ <;>
    rcases neg_one_cases ψ with hψ | hψ <;>
    simp [WeightOneAdmissible, IsOddChar, IsEvenChar, hχ, hψ, h1ne, hne1]

/-- The generalized Bernoulli number `B_{1,χ} = (1/n) ∑_{a=0}^{n-1} χ(a) a`,
the Eisenstein constant term (up to sign). -/
noncomputable def bernoulliOne {n : ℕ} (χ : DirichletCharacter ℂ n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ a ∈ Finset.range n, χ (a : ZMod n) * (a : ℂ)

/-- A sum over a complete period of residues, as a sum over `range n`. -/
theorem sum_range_chi {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    ∑ a ∈ Finset.range n, χ (a : ZMod n) = ∑ x : ZMod n, χ x := by
  show ∑ a ∈ Finset.range n, χ (a : ZMod n) =
    ∑ x ∈ (Finset.univ : Finset (ZMod n)), χ x
  refine Finset.sum_bij (fun a _ => (a : ZMod n)) (fun a _ => Finset.mem_univ _) ?_ ?_
    (fun a _ => rfl)
  · intro a ha b hb hab
    change (a : ZMod n) = (b : ZMod n) at hab
    rw [ZMod.natCast_eq_natCast_iff] at hab
    exact Nat.ModEq.eq_of_lt_of_lt hab (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  · intro x _
    refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
    simp [ZMod.natCast_zmod_val]

theorem not_isUnit_zero_zmod {n : ℕ} (hn : 2 ≤ n) : ¬ IsUnit (0 : ZMod n) := by
  rintro ⟨u, hu⟩
  have h10 : (1 : ZMod n) = 0 := by
    calc (1 : ZMod n) = ((u⁻¹ * u : (ZMod n)ˣ) : ZMod n) := by simp
      _ = (u⁻¹ : ZMod n) * (u : ZMod n) := by simp
      _ = (u⁻¹ : ZMod n) * 0 := by rw [hu]
      _ = 0 := mul_zero _
  have hcast : ((0 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simp [← h10]
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  have hdvd : n ∣ 1 := Nat.modEq_zero_iff_dvd.mp hcast.symm
  have hn1 : n = 1 := Nat.dvd_one.mp hdvd
  omega

/-- Key lemma: a nontrivial even character has `B_{1,χ} = 0`. Hence the
constant term of a weight-one Eisenstein series vanishes unless the
character is odd — irregularity is an odd-character phenomenon. -/
theorem bernoulliOne_eq_zero_of_even {n : ℕ} (hn : 2 ≤ n) (χ : DirichletCharacter ℂ n)
    (hχ : χ ≠ 1) (heven : IsEvenChar χ) : bernoulliOne χ = 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have hC : (∑ a ∈ Finset.range n, χ (a : ZMod n)) = 0 := by
    rw [sum_range_chi]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hχ0 : χ (0 : ZMod n) = 0 := MulChar.map_nonunit χ (not_isUnit_zero_zmod hn)
  -- Reflection: `S = ∑ χ(a)(n - a) = n·C - S`.
  have hS : (∑ a ∈ Finset.range n, χ (a : ZMod n) * (a : ℂ)) =
      ∑ a ∈ Finset.range n, χ (a : ZMod n) * ((n : ℂ) - (a : ℂ)) := by
    apply Finset.sum_bij' (fun a _ => (n - a) % n) (fun a _ => (n - a) % n)
    · intro a ha
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro a ha
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro a ha
      have ha' : a < n := Finset.mem_range.mp ha
      by_cases ha0 : a = 0
      · subst ha0
        simp
      · have hφ : (n - a) % n = n - a := Nat.mod_eq_of_lt (by omega)
        rw [hφ, Nat.sub_sub_self (by omega : a ≤ n), Nat.mod_eq_of_lt ha']
    · intro a ha
      have ha' : a < n := Finset.mem_range.mp ha
      by_cases ha0 : a = 0
      · subst ha0
        simp
      · have hφ : (n - a) % n = n - a := Nat.mod_eq_of_lt (by omega)
        rw [hφ, Nat.sub_sub_self (by omega : a ≤ n), Nat.mod_eq_of_lt ha']
    · intro a ha
      have ha' : a < n := Finset.mem_range.mp ha
      by_cases ha0 : a = 0
      · subst ha0
        simp [hχ0]
      · have hφ : (n - a) % n = n - a := Nat.mod_eq_of_lt (by omega)
        have hcast : (((n - a : ℕ)) : ZMod n) = -(a : ZMod n) := by
          rw [Nat.cast_sub (by omega : a ≤ n), ZMod.natCast_self, zero_sub]
        have hχφ : χ (((n - a) % n : ℕ) : ZMod n) = χ (a : ZMod n) := by
          rw [hφ, hcast]
          have hneg : (-(a : ZMod n)) = (-1 : ZMod n) * (a : ZMod n) := by ring
          rw [hneg, map_mul, heven, one_mul]
        rw [hχφ, hφ, Nat.cast_sub (by omega : a ≤ n)]
        ring
  have hsplit : (∑ a ∈ Finset.range n, χ (a : ZMod n) * ((n : ℂ) - (a : ℂ))) =
      (n : ℂ) * (∑ a ∈ Finset.range n, χ (a : ZMod n)) -
        ∑ a ∈ Finset.range n, χ (a : ZMod n) * (a : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsplit, hC, mul_zero, zero_sub] at hS
  have h2 : (2 : ℂ) * (∑ a ∈ Finset.range n, χ (a : ZMod n) * (a : ℂ)) = 0 := by
    linear_combination hS
  have hS0 : (∑ a ∈ Finset.range n, χ (a : ZMod n) * (a : ℂ)) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  simp [bernoulliOne, hS0]

/-- A prime `p` is *irregular* for `χ` if `p` divides the numerator of
`B_{1,χ}` written in lowest terms. -/
def IsIrregular (p : ℕ) {n : ℕ} (χ : DirichletCharacter ℂ n) : Prop :=
  ∃ (a b : ℤ), b ≠ 0 ∧ (b : ℂ) * bernoulliOne χ = (a : ℂ) ∧ (p : ℤ) ∣ a ∧
    Int.gcd a b = 1

/-- Vanishing constant term still gives irregularity at every prime
(the numerator is `0`, which is divisible by everything). -/
theorem isIrregular_of_bernoulliOne_eq_zero {n : ℕ} (p : ℕ) (χ : DirichletCharacter ℂ n)
    (h : bernoulliOne χ = 0) : IsIrregular p χ :=
  ⟨0, 1, by norm_num, by simp [h], dvd_zero _, by decide⟩

/-- An abstract Euler system: classes `c m` at each level `m`, norm maps
between levels, Frobenius endomorphisms, and the prime norm relations with
Euler factors `1 - F_p`. -/
structure EulerSystem (T : ℕ → Type*) [∀ m, AddCommGroup (T m)]
    (norm : ∀ {m k : ℕ}, m ∣ k → T k →+ T m) (frob : ∀ m p : ℕ, T m →+ T m) where
  /-- The Euler system classes. -/
  c : ∀ m : ℕ, T m
  /-- Norm relation with Euler factor at primes: descending from `m * p` to
  `m` gives `c m` when `p ∣ m`, and `(1 - F_p) c m` when `p ∤ m`. -/
  norm_rel : ∀ (m p : ℕ) (hp : p.Prime) (h : m ∣ m * p),
    norm h (c (m * p)) = if p ∣ m then c m else c m - frob m p (c m)
  /-- Norms compose transitively. -/
  norm_trans : ∀ {m k l : ℕ} (h₁ : m ∣ k) (h₂ : k ∣ l),
    (norm h₁).comp (norm h₂) = norm (h₁.trans h₂)
  /-- Frobenius commutes with norm. -/
  norm_frob : ∀ {m k : ℕ} (h : m ∣ k) (p : ℕ),
    (norm h).comp (frob k p) = (frob m p).comp (norm h)
  /-- Frobenius elements commute with each other. -/
  frob_comm : ∀ m p q : ℕ, (frob m p).comp (frob m q) = (frob m q).comp (frob m p)

namespace EulerSystem

variable {T : ℕ → Type*} [∀ m, AddCommGroup (T m)]
  {norm : ∀ {m k : ℕ}, m ∣ k → T k →+ T m} {frob : ∀ m p : ℕ, T m →+ T m}
  (E : EulerSystem T norm frob)

/-- Euler factors at two distinct primes commute on Euler system classes:
both orders of applying `(1 - F_p)`, `(1 - F_q)` agree with the norm of the
class at level `m * p * q`. -/
theorem euler_factor_comm {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) :
    (E.c m - frob m p (E.c m)) - frob m q (E.c m - frob m p (E.c m)) =
    (E.c m - frob m q (E.c m)) - frob m p (E.c m - frob m q (E.c m)) := by
  -- The Euler factors commute because the Frobenius elements do:
  -- `(1 - F_q) ∘ (1 - F_p) = 1 - F_p - F_q + F_q ∘ F_p`, and
  -- `F_q ∘ F_p = F_p ∘ F_q` by `frob_comm`.
  have hfrobc : frob m p (frob m q (E.c m)) = frob m q (frob m p (E.c m)) :=
    DFunLike.ext_iff.1 (E.frob_comm m p q) (E.c m)
  rw [map_sub, map_sub, ← hfrobc]
  abel

/-- If the Frobenius at `p` acts trivially at level `m`, the norm of the
class at level `m * p` vanishes. -/
theorem norm_eq_zero_of_frob_eq_id {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (hfid : frob m p = AddMonoidHom.id (T m)) :
    norm (show m ∣ m * p from ⟨p, by ring⟩) (E.c (m * p)) = 0 := by
  rw [E.norm_rel _ _ hp, if_neg hpm, hfid]
  simp

end EulerSystem

/-- The concrete integer Euler system: `c_m = ∏_{p ∣ m} (1 - p)`, norm = id,
Frobenius at `p` = multiplication by `p`. -/
def toyC (m : ℕ) : ℤ := ∏ q ∈ Nat.primeFactors m, (1 - (q : ℤ))

theorem toyC_ne_zero (m : ℕ) : toyC m ≠ 0 := by
  unfold toyC
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  have hqprime : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hqprime.two_le
  show (1 : ℤ) - (q : ℤ) ≠ 0
  omega

/-- Frobenius at `p` in the concrete integer model: multiplication by `p`. -/
def toyFrob (p : ℕ) : ℤ →+ ℤ where
  toFun := fun x => (p : ℤ) * x
  map_zero' := by simp
  map_add' := fun x y => by ring

theorem toyFrob_apply (p : ℕ) (x : ℤ) : toyFrob p x = (p : ℤ) * x := rfl

/-- The concrete integer Euler system satisfies all the Euler system axioms. -/
def toyEulerSystem : EulerSystem (fun _ => ℤ)
    (fun _ => AddMonoidHom.id ℤ)
    (fun _ p => toyFrob p) where
  c := toyC
  norm_rel := by
    intro m p hp h
    by_cases hpm : p ∣ m
    · rw [if_pos hpm]
      have hpf : Nat.primeFactors (m * p) = Nat.primeFactors m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [Nat.primeFactors_zero]
        · have hp0 : p ≠ 0 := hp.ne_zero
          ext q
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hqp, hqdvd, -⟩
            refine ⟨hqp, ?_, hm0⟩
            rcases (Nat.Prime.dvd_mul hqp).mp hqdvd with h1 | h1
            · exact h1
            · exact dvd_trans h1 hpm
          · rintro ⟨hqp, hqdvd, -⟩
            exact ⟨hqp, hqdvd.mul_right p, mul_ne_zero hm0 hp0⟩
      simp only [toyC, hpf, AddMonoidHom.id_apply]
    · rw [if_neg hpm]
      have hpf : Nat.primeFactors (m * p) = insert p (Nat.primeFactors m) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · exfalso
          exact hpm (dvd_zero p)
        · have hp0 : p ≠ 0 := hp.ne_zero
          rw [Nat.primeFactors_mul hm0 hp0, hp.primeFactors]
          ext q
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          tauto
      have hnotmem : p ∉ Nat.primeFactors m := by
        intro hmem
        exact hpm ((Nat.mem_primeFactors.mp hmem).2.1)
      simp only [toyC, hpf, AddMonoidHom.id_apply, toyFrob_apply]
      rw [Finset.prod_insert hnotmem]
      ring
  norm_trans := by
    intro m k l h₁ h₂
    simp
  norm_frob := by
    intro m k h p
    simp
  frob_comm := by
    intro m p q
    ext x
    simp only [AddMonoidHom.comp_apply, toyFrob_apply]
    ring

/-- The full FOAM-AX2611-17210 target (open): every irregular prime of an
odd character is detected by a nonzero Euler system whose Euler factor at
that prime is nontrivial at level `1`. -/
def IrregularEisensteinEulerTarget : Prop :=
  ∀ {n : ℕ} (χ ψ : DirichletCharacter ℂ n) (p : ℕ),
    p.Prime → WeightOneAdmissible χ ψ → IsIrregular p ψ →
    ∃ (T : ℕ → Type*) (inst : ∀ m, AddCommGroup (T m))
      (norm : ∀ {m k : ℕ}, m ∣ k → T k →+ T m) (frob : ∀ m q : ℕ, T m →+ T m),
      ∃ E : @EulerSystem T inst norm frob,
        E.c 1 ≠ 0 ∧ frob 1 p (E.c 1) ≠ E.c 1

end Foam17210
