module

public import Mathlib.Algebra.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
/-!
# Exact `2 × 2` Integer Smith Normal Form Pins

Exact integer normal-form witnesses, general Smith-pin invariance and uniqueness theorems,
unimodular gauge and transpose symmetries, the sharp entry-gcd primitivity characterization,
and canonical rank-2 Cartan matrix witnesses. No transcendence premise is asserted.
-/
@[expose] public section
namespace StacksFrontier.Examples.MonomialSmithPins
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
def pin (u m v : M) (n : ℤ) : Prop :=
  u*m*v = !![1,0;0,n] ∧ u.det*u.det=1 ∧ v.det*v.det=1
theorem square_mixed : pin !![0,-1;1,2] !![0,2;2,-1] !![0,1;1,2] 4 := by unfold pin; decide +kernel
theorem square_pi : pin !![0,1;1,0] !![0,2;1,0] (1:M) 2 := by unfold pin; decide +kernel
theorem square_period : pin !![1,0;2,-1] !![1,0;2,-1] (1:M) 1 := by unfold pin; decide +kernel
theorem hex_period : pin !![1,0;1,1] !![0,1;3,-1] !![0,1;1,0] 3 := by unfold pin; decide +kernel

private lemma ext_fin_two {A B : M}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma mul_apply_fin_two (A B : M) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma of_fin_two_00 (a b c d : ℤ) : (!![a, b; c, d] : M) 0 0 = a := rfl
private lemma of_fin_two_01 (a b c d : ℤ) : (!![a, b; c, d] : M) 0 1 = b := rfl
private lemma of_fin_two_10 (a b c d : ℤ) : (!![a, b; c, d] : M) 1 0 = c := rfl
private lemma of_fin_two_11 (a b c d : ℤ) : (!![a, b; c, d] : M) 1 1 = d := rfl

private lemma one_fin_two_00 : (1 : M) 0 0 = 1 := rfl
private lemma one_fin_two_01 : (1 : M) 0 1 = 0 := rfl
private lemma one_fin_two_10 : (1 : M) 1 0 = 0 := rfl
private lemma one_fin_two_11 : (1 : M) 1 1 = 1 := rfl

private lemma mul_of_fin_two (a b c d e f g h : ℤ) :
    (!![a, b; c, d] : M) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  apply ext_fin_two <;> rw [mul_apply_fin_two] <;> rfl

private lemma eq_one_or_neg_one_of_mul_self {a : ℤ} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have hfac : (a - 1) * (a + 1) = 0 := by
    calc (a - 1) * (a + 1) = a * a - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; omega
  · right; omega

/-! ## Determinant pinning and invariant-factor uniqueness -/

/-- Exact signed determinant identity of a `2 × 2` Smith pin. -/
theorem det_pin_eq {u m v : M} {n : ℤ} (h : pin u m v n) :
    u.det * m.det * v.det = n := by
  have hdet := congrArg Matrix.det h.1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of] at hdet
  omega

/-- Determinant-pin theorem: a Smith pin fixes `m.det` to `±n`. -/
theorem det_eq_or_neg_of_pin {u m v : M} {n : ℤ} (h : pin u m v n) :
    m.det = n ∨ m.det = -n := by
  have hdet := det_pin_eq h
  rcases eq_one_or_neg_one_of_mul_self h.2.1 with hu | hu <;>
    rcases eq_one_or_neg_one_of_mul_self h.2.2 with hv | hv <;>
    rw [hu, hv] at hdet
  · left; omega
  · right; omega
  · right; omega
  · left; omega

/-- A Smith pin fixes the absolute value of the determinant: `|m.det| = |n|`. -/
theorem abs_det_eq_abs_of_pin {u m v : M} {n : ℤ} (h : pin u m v n) :
    |m.det| = |n| := by
  rcases det_eq_or_neg_of_pin h with hm | hm
  · rw [hm]
  · rw [hm, abs_neg]

/-- A Smith pin fixes the squared determinant: `m.det ^ 2 = n ^ 2`. -/
theorem det_sq_eq_sq_of_pin {u m v : M} {n : ℤ} (h : pin u m v n) :
    m.det ^ 2 = n ^ 2 := by
  rcases det_eq_or_neg_of_pin h with hm | hm
  · rw [hm]
  · rw [hm, neg_sq]

/-- Uniqueness of the second Smith invariant factor up to sign (`|n₁| = |n₂|`). -/
theorem abs_eq_of_pin {u₁ v₁ u₂ v₂ m : M} {n₁ n₂ : ℤ}
    (h₁ : pin u₁ m v₁ n₁) (h₂ : pin u₂ m v₂ n₂) :
    |n₁| = |n₂| := by
  rw [← abs_det_eq_abs_of_pin h₁, abs_det_eq_abs_of_pin h₂]

/-- Uniqueness of the second Smith invariant factor up to sign (`n₁ = n₂ ∨ n₁ = -n₂`). -/
theorem eq_or_neg_of_pin {u₁ v₁ u₂ v₂ m : M} {n₁ n₂ : ℤ}
    (h₁ : pin u₁ m v₁ n₁) (h₂ : pin u₂ m v₂ n₂) :
    n₁ = n₂ ∨ n₁ = -n₂ :=
  abs_eq_abs.mp (abs_eq_of_pin h₁ h₂)

/-- The canonical nonnegative second Smith invariant factor is uniquely determined by `m`. -/
theorem eq_of_pin_nonneg {u₁ v₁ u₂ v₂ m : M} {n₁ n₂ : ℤ}
    (h₁ : pin u₁ m v₁ n₁) (h₂ : pin u₂ m v₂ n₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    n₁ = n₂ := by
  have h := abs_eq_of_pin h₁ h₂
  rwa [abs_of_nonneg hn₁, abs_of_nonneg hn₂] at h

/-- A nonnegative Smith invariant factor equals `|m.det|`. -/
theorem eq_abs_det_of_pin_nonneg {u m v : M} {n : ℤ}
    (h : pin u m v n) (hn : 0 ≤ n) :
    n = |m.det| := by
  rw [abs_det_eq_abs_of_pin h, abs_of_nonneg hn]

/-! ## Unimodular inverse, gauge equivalence, transpose duality, and sign normalization -/

/-- Explicit unimodular inverse of a `2 × 2` integer matrix satisfying `a.det * a.det = 1`. -/
def unimodInv (a : M) : M :=
  !![a.det * a 1 1, -(a.det * a 0 1); -(a.det * a 1 0), a.det * a 0 0]

theorem mul_unimodInv {a : M} (ha : a.det * a.det = 1) :
    a * unimodInv a = 1 := by
  have hdet : a.det = a 0 0 * a 1 1 - a 0 1 * a 1 0 := Matrix.det_fin_two a
  apply ext_fin_two
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_00, of_fin_two_10, one_fin_two_00]
    calc a 0 0 * (a.det * a 1 1) + a 0 1 * -(a.det * a 1 0)
        = a.det * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by ring
      _ = a.det * a.det := by rw [← hdet]
      _ = 1 := ha
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_01, of_fin_two_11, one_fin_two_01]
    ring
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_00, of_fin_two_10, one_fin_two_10]
    ring
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_01, of_fin_two_11, one_fin_two_11]
    calc a 1 0 * -(a.det * a 0 1) + a 1 1 * (a.det * a 0 0)
        = a.det * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by ring
      _ = a.det * a.det := by rw [← hdet]
      _ = 1 := ha

theorem unimodInv_mul {a : M} (ha : a.det * a.det = 1) :
    unimodInv a * a = 1 := by
  have hdet : a.det = a 0 0 * a 1 1 - a 0 1 * a 1 0 := Matrix.det_fin_two a
  apply ext_fin_two
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_00, of_fin_two_01, one_fin_two_00]
    calc a.det * a 1 1 * a 0 0 + -(a.det * a 0 1) * a 1 0
        = a.det * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by ring
      _ = a.det * a.det := by rw [← hdet]
      _ = 1 := ha
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_00, of_fin_two_01, one_fin_two_01]
    ring
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_10, of_fin_two_11, one_fin_two_10]
    ring
  · rw [mul_apply_fin_two, unimodInv, of_fin_two_10, of_fin_two_11, one_fin_two_11]
    calc -(a.det * a 1 0) * a 0 1 + a.det * a 0 0 * a 1 1
        = a.det * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by ring
      _ = a.det * a.det := by rw [← hdet]
      _ = 1 := ha

theorem det_unimodInv {a : M} (ha : a.det * a.det = 1) :
    (unimodInv a).det = a.det := by
  have hdet : a.det = a 0 0 * a 1 1 - a 0 1 * a 1 0 := Matrix.det_fin_two a
  rw [unimodInv, Matrix.det_fin_two_of]
  calc a.det * a 1 1 * (a.det * a 0 0) - -(a.det * a 0 1) * -(a.det * a 1 0)
      = (a.det * a.det) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by ring
    _ = 1 * a.det := by rw [ha, ← hdet]
    _ = a.det := one_mul _

private lemma det_mul_sq_one {a b : M} (ha : a.det * a.det = 1) (hb : b.det * b.det = 1) :
    (a * b).det * (a * b).det = 1 := by
  rw [Matrix.det_mul]
  calc a.det * b.det * (a.det * b.det) = (a.det * a.det) * (b.det * b.det) := by ring
    _ = 1 * 1 := by rw [ha, hb]
    _ = 1 := one_mul 1

/-- Every unimodular matrix is pinned to the identity normal form `!![1, 0; 0, 1]`. -/
theorem pin_of_unimod {m : M} (hm : m.det * m.det = 1) :
    pin (unimodInv m) m (1 : M) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_one, unimodInv_mul hm]
    exact ext_fin_two rfl rfl rfl rfl
  · rw [det_unimodInv hm]; exact hm
  · rw [Matrix.det_one]; ring

/-- Unimodular equivalence (absorption): a pin for `a * m * b` descends to a pin for `m`. -/
theorem pin_of_mul_unimod {u m v a b : M} {n : ℤ}
    (h : pin u (a * m * b) v n)
    (ha : a.det * a.det = 1) (hb : b.det * b.det = 1) :
    pin (u * a) m (b * v) n := by
  refine ⟨?_, det_mul_sq_one h.2.1 ha, det_mul_sq_one hb h.2.2⟩
  calc u * a * m * (b * v) = u * (a * m * b) * v := by simp only [Matrix.mul_assoc]
    _ = !![1, 0; 0, n] := h.1

/-- Unimodular equivalence (transport): a pin for `m` transports to `a * m * b`. -/
theorem pin_mul_unimod {u m v a b : M} {n : ℤ}
    (h : pin u m v n)
    (ha : a.det * a.det = 1) (hb : b.det * b.det = 1) :
    pin (u * unimodInv a) (a * m * b) (unimodInv b * v) n := by
  have hainv : (unimodInv a).det * (unimodInv a).det = 1 := by rw [det_unimodInv ha]; exact ha
  have hbinv : (unimodInv b).det * (unimodInv b).det = 1 := by rw [det_unimodInv hb]; exact hb
  refine ⟨?_, det_mul_sq_one h.2.1 hainv, det_mul_sq_one hbinv h.2.2⟩
  calc u * unimodInv a * (a * m * b) * (unimodInv b * v)
      = u * ((unimodInv a * a) * m * (b * unimodInv b)) * v := by simp only [Matrix.mul_assoc]
    _ = u * (1 * m * 1) * v := by rw [unimodInv_mul ha, mul_unimodInv hb]
    _ = u * m * v := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = !![1, 0; 0, n] := h.1

/-- Unimodular equivalence preserves existence of a Smith pin with invariant factor `n`. -/
theorem exists_pin_mul_unimod_iff {m a b : M} {n : ℤ}
    (ha : a.det * a.det = 1) (hb : b.det * b.det = 1) :
    (∃ u v, pin u (a * m * b) v n) ↔ (∃ u v, pin u m v n) := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u * a, b * v, pin_of_mul_unimod h ha hb⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u * unimodInv a, unimodInv b * v, pin_mul_unimod h ha hb⟩

/-- Stabilizer gauge symmetry: any unimodular pair `(u', v')` stabilizing `!![1, 0; 0, n]`
acts on the left/right witnesses of a pin. -/
theorem pin_gauge_stabilizer {u m v u' v' : M} {n : ℤ}
    (h : pin u m v n)
    (hu' : u'.det * u'.det = 1) (hv' : v'.det * v'.det = 1)
    (hstab : u' * !![1, 0; 0, n] * v' = !![1, 0; 0, n]) :
    pin (u' * u) m (v * v') n := by
  refine ⟨?_, det_mul_sq_one hu' h.2.1, det_mul_sq_one h.2.2 hv'⟩
  calc u' * u * m * (v * v') = u' * (u * m * v) * v' := by simp only [Matrix.mul_assoc]
    _ = u' * !![1, 0; 0, n] * v' := by rw [h.1]
    _ = !![1, 0; 0, n] := hstab

/-- Lower-triangular shear gauge symmetry of a Smith pin. -/
theorem pin_lower_shear {u m v : M} {n : ℤ} (k : ℤ) (h : pin u m v n) :
    pin (!![1, 0; k * n, 1] * u) m (v * !![1, 0; -k, 1]) n := by
  apply pin_gauge_stabilizer h
  · rw [Matrix.det_fin_two_of]; ring
  · rw [Matrix.det_fin_two_of]; ring
  · rw [mul_of_fin_two, mul_of_fin_two]
    apply ext_fin_two
    · rw [of_fin_two_00, of_fin_two_00]; ring
    · rw [of_fin_two_01, of_fin_two_01]; ring
    · rw [of_fin_two_10, of_fin_two_10]; ring
    · rw [of_fin_two_11, of_fin_two_11]; ring

/-- Upper-triangular shear gauge symmetry of a Smith pin. -/
theorem pin_upper_shear {u m v : M} {n : ℤ} (k : ℤ) (h : pin u m v n) :
    pin (!![1, -k; 0, 1] * u) m (v * !![1, k * n; 0, 1]) n := by
  apply pin_gauge_stabilizer h
  · rw [Matrix.det_fin_two_of]; ring
  · rw [Matrix.det_fin_two_of]; ring
  · rw [mul_of_fin_two, mul_of_fin_two]
    apply ext_fin_two
    · rw [of_fin_two_00, of_fin_two_00]; ring
    · rw [of_fin_two_01, of_fin_two_01]; ring
    · rw [of_fin_two_10, of_fin_two_10]; ring
    · rw [of_fin_two_11, of_fin_two_11]; ring

/-- Transpose duality: a Smith pin for `m` yields a Smith pin for `mᵀ` with the same `n`. -/
theorem pin_transpose {u m v : M} {n : ℤ} (h : pin u m v n) :
    pin vᵀ mᵀ uᵀ n := by
  refine ⟨?_, ?_, ?_⟩
  · calc vᵀ * mᵀ * uᵀ = vᵀ * (mᵀ * uᵀ) := Matrix.mul_assoc _ _ _
      _ = vᵀ * (u * m)ᵀ := by rw [← Matrix.transpose_mul]
      _ = (u * m * v)ᵀ := by rw [← Matrix.transpose_mul]
      _ = !![1, 0; 0, n]ᵀ := by rw [h.1]
      _ = !![1, 0; 0, n] := ext_fin_two rfl rfl rfl rfl
  · rw [Matrix.det_transpose]; exact h.2.2
  · rw [Matrix.det_transpose]; exact h.2.1

/-- Transpose duality is an equivalence. -/
theorem pin_transpose_iff {u m v : M} {n : ℤ} :
    pin vᵀ mᵀ uᵀ n ↔ pin u m v n := by
  constructor
  · intro h
    simpa only [Matrix.transpose_transpose] using pin_transpose h
  · exact pin_transpose

/-- Left sign-flip symmetry: multiplying `u` on the left by `!![1, 0; 0, -1]` negates `n`. -/
theorem pin_flip_left {u m v : M} {n : ℤ} (h : pin u m v n) :
    pin (!![1, 0; 0, -1] * u) m v (-n) := by
  have hflip : (!![1, 0; 0, -1] : M).det * (!![1, 0; 0, -1] : M).det = 1 := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨?_, det_mul_sq_one hflip h.2.1, h.2.2⟩
  calc !![1, 0; 0, -1] * u * m * v
      = !![1, 0; 0, -1] * (u * m * v) := by simp only [Matrix.mul_assoc]
    _ = !![1, 0; 0, -1] * !![1, 0; 0, n] := by rw [h.1]
    _ = !![1, 0; 0, -n] := by
      apply ext_fin_two
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_00, of_fin_two_10,
          of_fin_two_00]; ring
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_01, of_fin_two_11,
          of_fin_two_01]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_00, of_fin_two_10,
          of_fin_two_10]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_01, of_fin_two_11,
          of_fin_two_11]; ring

/-- Right sign-flip symmetry: multiplying `v` on the right by `!![1, 0; 0, -1]` negates `n`. -/
theorem pin_flip_right {u m v : M} {n : ℤ} (h : pin u m v n) :
    pin u m (v * !![1, 0; 0, -1]) (-n) := by
  have hflip : (!![1, 0; 0, -1] : M).det * (!![1, 0; 0, -1] : M).det = 1 := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨?_, h.2.1, det_mul_sq_one h.2.2 hflip⟩
  calc u * m * (v * !![1, 0; 0, -1])
      = (u * m * v) * !![1, 0; 0, -1] := by simp only [Matrix.mul_assoc]
    _ = !![1, 0; 0, n] * !![1, 0; 0, -1] := by rw [h.1]
    _ = !![1, 0; 0, -n] := by
      apply ext_fin_two
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_00, of_fin_two_10,
          of_fin_two_00]; ring
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_01, of_fin_two_11,
          of_fin_two_01]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_00, of_fin_two_10,
          of_fin_two_10]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_01, of_fin_two_11,
          of_fin_two_11]; ring

/-- Left sign-flip is an involution on Smith pins. -/
theorem pin_flip_left_iff {u m v : M} {n : ℤ} :
    pin (!![1, 0; 0, -1] * u) m v (-n) ↔ pin u m v n := by
  constructor
  · intro h
    have h' := pin_flip_left h
    have hsq : (!![1, 0; 0, -1] : M) * !![1, 0; 0, -1] = 1 := by
      apply ext_fin_two
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_10, one_fin_two_00]; ring
      · rw [mul_apply_fin_two, of_fin_two_00, of_fin_two_01, of_fin_two_11, one_fin_two_01]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_00, one_fin_two_10]; ring
      · rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11, of_fin_two_01, one_fin_two_11]; ring
    rw [← Matrix.mul_assoc, hsq, Matrix.one_mul, neg_neg] at h'
    exact h'
  · exact pin_flip_left

/-- Simultaneous left and right sign-flip preserves `n`. -/
theorem pin_flip_both {u m v : M} {n : ℤ} (h : pin u m v n) :
    pin (!![1, 0; 0, -1] * u) m (v * !![1, 0; 0, -1]) n := by
  simpa only [neg_neg] using pin_flip_right (pin_flip_left h)

/-- Canonical nonnegative normalization: every Smith pin normalizes to `|n| ≥ 0`. -/
theorem pin_abs {u m v : M} {n : ℤ} (h : pin u m v n) :
    pin (if 0 ≤ n then u else !![1, 0; 0, -1] * u) m v |n| := by
  split_ifs with hn
  · rw [abs_of_nonneg hn]
    exact h
  · rw [abs_of_neg (lt_of_not_ge hn)]
    exact pin_flip_left h

/-- Every pinnable matrix admits a canonical nonnegative pin with invariant factor `|m.det|`. -/
theorem exists_pin_abs_det {m : M} (h : ∃ u v n, pin u m v n) :
    ∃ u v, pin u m v |m.det| := by
  rcases h with ⟨u, v, n, hpin⟩
  refine ⟨if 0 ≤ n then u else !![1, 0; 0, -1] * u, v, ?_⟩
  rw [abs_det_eq_abs_of_pin hpin]
  exact pin_abs hpin

/-! ## Entry-gcd primitivity obstruction and exact Smith-pin characterization -/

/-- Entrywise divisibility is preserved by left matrix multiplication. -/
theorem dvd_mul_right_of_dvd {d : ℤ} {a b : M} (hb : ∀ i j, d ∣ b i j) (i j : Fin 2) :
    d ∣ (a * b) i j := by
  rw [mul_apply_fin_two]
  exact dvd_add (dvd_mul_of_dvd_right (hb 0 j) _) (dvd_mul_of_dvd_right (hb 1 j) _)

/-- Entrywise divisibility is preserved by right matrix multiplication. -/
theorem dvd_mul_left_of_dvd {d : ℤ} {a b : M} (ha : ∀ i j, d ∣ a i j) (i j : Fin 2) :
    d ∣ (a * b) i j := by
  rw [mul_apply_fin_two]
  exact dvd_add (dvd_mul_of_dvd_left (ha i 0) _) (dvd_mul_of_dvd_left (ha i 1) _)

/-- Entry-gcd primitivity obstruction: any common divisor of all four entries of a pinned
matrix must divide `1`. -/
theorem dvd_one_of_pin {u m v : M} {n d : ℤ}
    (h : pin u m v n) (hd : ∀ i j, d ∣ m i j) :
    d ∣ 1 := by
  have h00 : d ∣ (u * m * v) 0 0 :=
    dvd_mul_left_of_dvd (fun i j => dvd_mul_right_of_dvd hd i j) 0 0
  rw [h.1, of_fin_two_00] at h00
  exact h00

/-- Any common divisor of all four entries of a pinned matrix is a unit. -/
theorem isUnit_of_dvd_of_pin {u m v : M} {n d : ℤ}
    (h : pin u m v n) (hd : ∀ i j, d ∣ m i j) :
    IsUnit d :=
  isUnit_of_dvd_one (dvd_one_of_pin h hd)

/-- No integer `d > 1` divides all four entries of a pinned matrix. -/
theorem not_gt_one_of_dvd_of_pin {u m v : M} {n d : ℤ}
    (h : pin u m v n) (hd : ∀ i j, d ∣ m i j) :
    ¬ 1 < d := by
  have hd1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (dvd_one_of_pin h hd)
  omega

/-- No prime integer divides all four entries of a pinned matrix. -/
theorem not_prime_dvd_all_of_pin {u m v : M} {n p : ℤ}
    (h : pin u m v n) (hp : Prime p) :
    ¬ ∀ i j, p ∣ m i j := by
  intro hd
  exact hp.not_isUnit (isUnit_of_dvd_of_pin h hd)

/-- Obstruction criterion: a matrix whose four entries share a divisor `d > 1` has no Smith pin. -/
theorem not_pin_of_common_divisor {m : M} {d : ℤ}
    (hd1 : 1 < d) (hd : ∀ i j, d ∣ m i j) :
    ¬ ∃ u v n, pin u m v n := by
  rintro ⟨u, v, n, hpin⟩
  exact not_gt_one_of_dvd_of_pin hpin hd hd1

/-- Obstruction criterion: a matrix whose four entries share a prime factor has no Smith pin. -/
theorem not_pin_of_prime_dvd_all {m : M} {p : ℤ}
    (hp : Prime p) (hd : ∀ i j, p ∣ m i j) :
    ¬ ∃ u v n, pin u m v n := by
  rintro ⟨u, v, n, hpin⟩
  exact not_prime_dvd_all_of_pin hpin hp hd

private lemma swap_entry_00 (m : M) (i j : Fin 2) :
    ((if i = 0 then (1 : M) else !![0, 1; 1, 0]) * m *
      (if j = 0 then (1 : M) else !![0, 1; 1, 0])) 0 0 = m i j := by
  match i, j with
  | 0, 0 =>
    split_ifs <;> first | omega | (rw [Matrix.one_mul, Matrix.mul_one])
  | 0, 1 =>
    split_ifs <;> first
      | omega
      | (rw [Matrix.one_mul, mul_apply_fin_two, of_fin_two_00, of_fin_two_10]; ring)
  | 1, 0 =>
    split_ifs <;> first
      | omega
      | (rw [Matrix.mul_one, mul_apply_fin_two, of_fin_two_00, of_fin_two_01]; ring)
  | 1, 1 =>
    split_ifs <;> first
      | omega
      | (rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
          of_fin_two_00, of_fin_two_01, of_fin_two_10]; ring)

private lemma elim_off_diag (m₁ : M) (q₁ q₂ : ℤ)
    (hq₁ : m₁ 0 1 = m₁ 0 0 * q₁) (hq₂ : m₁ 1 0 = m₁ 0 0 * q₂) :
    !![1, 0; -q₂, 1] * m₁ * !![1, -q₁; 0, 1] =
      !![m₁ 0 0, 0; 0, m₁ 1 1 - q₂ * (m₁ 0 0 * q₁)] := by
  apply ext_fin_two
  · rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
      of_fin_two_00, of_fin_two_01, of_fin_two_00, of_fin_two_10, of_fin_two_00]
    ring
  · rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
      of_fin_two_00, of_fin_two_01, of_fin_two_01, of_fin_two_11, of_fin_two_01, hq₁]
    ring
  · rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
      of_fin_two_10, of_fin_two_11, of_fin_two_00, of_fin_two_10, of_fin_two_10, hq₂]
    ring
  · rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
      of_fin_two_10, of_fin_two_11, of_fin_two_01, of_fin_two_11, of_fin_two_11, hq₁, hq₂]
    ring

private theorem exists_smith_normal_form_nonzero :
    ∀ (k : ℕ) (m : M), (∃ i j, m i j ≠ 0 ∧ (m i j).natAbs = k) →
      ∃ u v : M, ∃ a b : ℤ,
        u.det * u.det = 1 ∧ v.det * v.det = 1 ∧ u * m * v = !![a, 0; 0, b] ∧ a ∣ b := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro m ⟨i, j, hne, hnat⟩
    let u₁ : M := if i = 0 then 1 else !![0, 1; 1, 0]
    let v₁ : M := if j = 0 then 1 else !![0, 1; 1, 0]
    have hu₁ : u₁.det * u₁.det = 1 := by
      dsimp only [u₁]
      split_ifs
      · rw [Matrix.det_one]; ring
      · rw [Matrix.det_fin_two_of]; ring
    have hv₁ : v₁.det * v₁.det = 1 := by
      dsimp only [v₁]
      split_ifs
      · rw [Matrix.det_one]; ring
      · rw [Matrix.det_fin_two_of]; ring
    let m₁ : M := u₁ * m * v₁
    have hm₁00 : m₁ 0 0 = m i j := swap_entry_00 m i j
    have ha : m₁ 0 0 ≠ 0 := by rw [hm₁00]; exact hne
    have hanat : (m₁ 0 0).natAbs = k := by rw [hm₁00]; exact hnat
    by_cases hab : m₁ 0 0 ∣ m₁ 0 1
    · by_cases hac : m₁ 0 0 ∣ m₁ 1 0
      · rcases hab with ⟨q₁, hq₁⟩
        rcases hac with ⟨q₂, hq₂⟩
        let u₂ : M := !![1, 0; -q₂, 1]
        let v₂ : M := !![1, -q₁; 0, 1]
        have hu₂ : u₂.det * u₂.det = 1 := by
          dsimp only [u₂]; rw [Matrix.det_fin_two_of]; ring
        have hv₂ : v₂.det * v₂.det = 1 := by
          dsimp only [v₂]; rw [Matrix.det_fin_two_of]; ring
        let d' : ℤ := m₁ 1 1 - q₂ * (m₁ 0 0 * q₁)
        let m₂ : M := u₂ * m₁ * v₂
        have hm₂ : m₂ = !![m₁ 0 0, 0; 0, d'] := elim_off_diag m₁ q₁ q₂ hq₁ hq₂
        by_cases had' : m₁ 0 0 ∣ d'
        · refine ⟨u₂ * u₁, v₁ * v₂, m₁ 0 0, d',
            det_mul_sq_one hu₂ hu₁, det_mul_sq_one hv₁ hv₂, ?_, had'⟩
          calc u₂ * u₁ * m * (v₁ * v₂)
              = u₂ * (u₁ * m * v₁) * v₂ := by simp only [Matrix.mul_assoc]
            _ = !![m₁ 0 0, 0; 0, d'] := hm₂
        · let q : ℤ := d' / m₁ 0 0
          let u₃ : M := !![1, 1; 0, 1]
          let v₃ : M := !![1, -q; 0, 1]
          have hu₃ : u₃.det * u₃.det = 1 := by
            dsimp only [u₃]; rw [Matrix.det_fin_two_of]; ring
          have hv₃ : v₃.det * v₃.det = 1 := by
            dsimp only [v₃]; rw [Matrix.det_fin_two_of]; ring
          let m₃ : M := u₃ * m₂ * v₃
          have hm₃01 : m₃ 0 1 = d' % m₁ 0 0 := by
            have hdiv := Int.emod_add_mul_ediv d' (m₁ 0 0)
            dsimp only [m₃, u₃, v₃, q]
            rw [hm₂, mul_of_fin_two, mul_of_fin_two, of_fin_two_01]
            calc (1 * m₁ 0 0 + 1 * 0) * -(d' / m₁ 0 0) + (1 * 0 + 1 * d') * 1
                = d' - m₁ 0 0 * (d' / m₁ 0 0) := by ring
              _ = d' % m₁ 0 0 := by omega
          have hrem_ne : d' % m₁ 0 0 ≠ 0 := by
            intro h0
            exact had' (Int.dvd_iff_emod_eq_zero.mpr h0)
          have hrem_nonneg : 0 ≤ d' % m₁ 0 0 := Int.emod_nonneg d' ha
          have hrem_lt := Int.emod_lt d' ha
          have hlt : (m₃ 0 1).natAbs < k := by
            rw [hm₃01, ← hanat]
            omega
          rcases ih (m₃ 0 1).natAbs hlt m₃ ⟨0, 1, by rw [hm₃01]; exact hrem_ne, rfl⟩ with
            ⟨u', v', a', b', hu', hv', hdiag, hdvd⟩
          refine ⟨u' * u₃ * u₂ * u₁, v₁ * v₂ * v₃ * v', a', b',
            det_mul_sq_one (det_mul_sq_one (det_mul_sq_one hu' hu₃) hu₂) hu₁,
            det_mul_sq_one (det_mul_sq_one (det_mul_sq_one hv₁ hv₂) hv₃) hv', ?_, hdvd⟩
          calc u' * u₃ * u₂ * u₁ * m * (v₁ * v₂ * v₃ * v')
              = u' * (u₃ * (u₂ * (u₁ * m * v₁) * v₂) * v₃) * v' := by
                simp only [Matrix.mul_assoc]
            _ = !![a', 0; 0, b'] := hdiag
      · let q : ℤ := m₁ 1 0 / m₁ 0 0
        let u₂ : M := !![1, 0; -q, 1]
        have hu₂ : u₂.det * u₂.det = 1 := by
          dsimp only [u₂]; rw [Matrix.det_fin_two_of]; ring
        let m₂ : M := u₂ * m₁
        have hm₂10 : m₂ 1 0 = m₁ 1 0 % m₁ 0 0 := by
          have hdiv := Int.emod_add_mul_ediv (m₁ 1 0) (m₁ 0 0)
          dsimp only [m₂, u₂, q]
          rw [mul_apply_fin_two, of_fin_two_10, of_fin_two_11]
          calc -(m₁ 1 0 / m₁ 0 0) * m₁ 0 0 + 1 * m₁ 1 0
              = m₁ 1 0 - m₁ 0 0 * (m₁ 1 0 / m₁ 0 0) := by ring
            _ = m₁ 1 0 % m₁ 0 0 := by omega
        have hrem_ne : m₁ 1 0 % m₁ 0 0 ≠ 0 := by
          intro h0
          exact hac (Int.dvd_iff_emod_eq_zero.mpr h0)
        have hrem_nonneg : 0 ≤ m₁ 1 0 % m₁ 0 0 := Int.emod_nonneg (m₁ 1 0) ha
        have hrem_lt := Int.emod_lt (m₁ 1 0) ha
        have hlt : (m₂ 1 0).natAbs < k := by
          rw [hm₂10, ← hanat]
          omega
        rcases ih (m₂ 1 0).natAbs hlt m₂ ⟨1, 0, by rw [hm₂10]; exact hrem_ne, rfl⟩ with
          ⟨u', v', a', b', hu', hv', hdiag, hdvd⟩
        refine ⟨u' * u₂ * u₁, v₁ * v', a', b',
          det_mul_sq_one (det_mul_sq_one hu' hu₂) hu₁,
          det_mul_sq_one hv₁ hv', ?_, hdvd⟩
        calc u' * u₂ * u₁ * m * (v₁ * v')
            = u' * (u₂ * (u₁ * m * v₁)) * v' := by simp only [Matrix.mul_assoc]
          _ = !![a', 0; 0, b'] := hdiag
    · let q : ℤ := m₁ 0 1 / m₁ 0 0
      let v₂ : M := !![1, -q; 0, 1]
      have hv₂ : v₂.det * v₂.det = 1 := by
        dsimp only [v₂]; rw [Matrix.det_fin_two_of]; ring
      let m₂ : M := m₁ * v₂
      have hm₂01 : m₂ 0 1 = m₁ 0 1 % m₁ 0 0 := by
        have hdiv := Int.emod_add_mul_ediv (m₁ 0 1) (m₁ 0 0)
        dsimp only [m₂, v₂, q]
        rw [mul_apply_fin_two, of_fin_two_01, of_fin_two_11]
        calc m₁ 0 0 * -(m₁ 0 1 / m₁ 0 0) + m₁ 0 1 * 1
            = m₁ 0 1 - m₁ 0 0 * (m₁ 0 1 / m₁ 0 0) := by ring
          _ = m₁ 0 1 % m₁ 0 0 := by omega
      have hrem_ne : m₁ 0 1 % m₁ 0 0 ≠ 0 := by
        intro h0
        exact hab (Int.dvd_iff_emod_eq_zero.mpr h0)
      have hrem_nonneg : 0 ≤ m₁ 0 1 % m₁ 0 0 := Int.emod_nonneg (m₁ 0 1) ha
      have hrem_lt := Int.emod_lt (m₁ 0 1) ha
      have hlt : (m₂ 0 1).natAbs < k := by
        rw [hm₂01, ← hanat]
        omega
      rcases ih (m₂ 0 1).natAbs hlt m₂ ⟨0, 1, by rw [hm₂01]; exact hrem_ne, rfl⟩ with
        ⟨u', v', a', b', hu', hv', hdiag, hdvd⟩
      refine ⟨u' * u₁, v₁ * v₂ * v', a', b',
        det_mul_sq_one hu' hu₁,
        det_mul_sq_one (det_mul_sq_one hv₁ hv₂) hv', ?_, hdvd⟩
      calc u' * u₁ * m * (v₁ * v₂ * v')
          = u' * (u₁ * m * v₁ * v₂) * v' := by simp only [Matrix.mul_assoc]
        _ = !![a', 0; 0, b'] := hdiag

/-- Every `2 × 2` integer matrix admits a Smith normal form `u * m * v = !![a, 0; 0, b]`
with `a ∣ b` and unimodular `u, v`. -/
theorem exists_smith_normal_form (m : M) :
    ∃ u v : M, ∃ a b : ℤ,
      u.det * u.det = 1 ∧ v.det * v.det = 1 ∧ u * m * v = !![a, 0; 0, b] ∧ a ∣ b := by
  by_cases hm : ∃ i j, m i j ≠ 0
  · rcases hm with ⟨i, j, hne⟩
    exact exists_smith_normal_form_nonzero (m i j).natAbs m ⟨i, j, hne, rfl⟩
  · refine ⟨1, 1, 0, 0, ?_, ?_, ?_, dvd_refl 0⟩
    · rw [Matrix.det_one]; ring
    · rw [Matrix.det_one]; ring
    · rw [Matrix.one_mul, Matrix.mul_one]
      have hzero : ∀ i j, m i j = 0 := by
        intro i j
        by_contra hne
        exact hm ⟨i, j, hne⟩
      exact ext_fin_two (hzero 0 0) (hzero 0 1) (hzero 1 0) (hzero 1 1)

/-- Exact characterization of Smith-pin existence: a `2 × 2` integer matrix admits a Smith pin
if and only if its entries are primitive (their only common divisors divide `1`). -/
theorem exists_pin_iff_primitive (m : M) :
    (∃ u v n, pin u m v n) ↔ (∀ d : ℤ, (∀ i j, d ∣ m i j) → d ∣ 1) := by
  constructor
  · rintro ⟨u, v, n, hpin⟩ d hd
    exact dvd_one_of_pin hpin hd
  · intro hprim
    rcases exists_smith_normal_form m with ⟨u, v, a, b, hu, hv, hdiag, hab⟩
    have ha_diag : ∀ i j, a ∣ (u * m * v) i j := by
      intro i j
      rw [hdiag]
      fin_cases i <;> fin_cases j
      · exact dvd_refl a
      · exact dvd_zero a
      · exact dvd_zero a
      · exact hab
    have ha_m : ∀ i j, a ∣ m i j := by
      intro i j
      have hm_eq : m = unimodInv u * (u * m * v) * unimodInv v := by
        calc m = 1 * m * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = unimodInv u * u * m * (v * unimodInv v) := by
            rw [unimodInv_mul hu, mul_unimodInv hv]
          _ = unimodInv u * (u * m * v) * unimodInv v := by simp only [Matrix.mul_assoc]
      rw [hm_eq]
      exact dvd_mul_left_of_dvd (fun i' j' => dvd_mul_right_of_dvd ha_diag i' j') i j
    have ha1 : a ∣ 1 := hprim a ha_m
    have ha_cases : a = 1 ∨ a = -1 := by
      rcases ha1 with ⟨k, hk⟩
      have h1 : a ≤ 1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) ⟨k, hk⟩
      have h2 : -1 ≤ a := by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) ⟨-k, by
          calc (1 : ℤ) = a * k := hk
            _ = (-a) * (-k) := by ring⟩
        omega
      have hsq : a * a = 1 := by
        rcases lt_or_eq_of_le h2 with hgt | heq
        · rcases lt_or_eq_of_le h1 with hlt | heq'
          · have ha0 : a = 0 := by omega
            rw [ha0, zero_mul] at hk; omega
          · rw [heq']; ring
        · rw [← heq]; ring
      exact eq_one_or_neg_one_of_mul_self hsq
    rcases ha_cases with rfl | rfl
    · exact ⟨u, v, b, hdiag, hu, hv⟩
    · refine ⟨-u, v, -b, ?_, ?_, hv⟩
      · calc (-u) * m * v = -(u * m * v) := by simp only [Matrix.neg_mul]
          _ = -!![-1, 0; 0, b] := by rw [hdiag]
          _ = !![1, 0; 0, -b] := by
            apply ext_fin_two
            · rw [Matrix.neg_apply, of_fin_two_00, of_fin_two_00]; ring
            · rw [Matrix.neg_apply, of_fin_two_01, of_fin_two_01]; ring
            · rw [Matrix.neg_apply, of_fin_two_10, of_fin_two_10]; ring
            · rw [Matrix.neg_apply, of_fin_two_11, of_fin_two_11]
      · have hneg : (-u).det = u.det := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two,
            Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply]
          ring
        rw [hneg]
        exact hu

/-- Exact canonical characterization: `m` admits a canonical nonnegative pin with invariant
factor `|m.det|` if and only if `m` is primitive. -/
theorem exists_pin_abs_det_iff_primitive (m : M) :
    (∃ u v, pin u m v |m.det|) ↔ (∀ d : ℤ, (∀ i j, d ∣ m i j) → d ∣ 1) := by
  constructor
  · rintro ⟨u, v, hpin⟩ d hd
    exact dvd_one_of_pin hpin hd
  · intro hprim
    exact exists_pin_abs_det ((exists_pin_iff_primitive m).mpr hprim)

/-! ## Canonical rank-2 crystallographic / Cartan matrix Smith pins -/

/-- The `A₂` Cartan matrix `!![2, -1; -1, 2]` (determinant `3`). -/
abbrev cartanA2 : M := !![2, -1; -1, 2]

/-- The `B₂` Cartan matrix `!![2, -1; -2, 2]` (determinant `2`). -/
abbrev cartanB2 : M := !![2, -1; -2, 2]

/-- The `C₂` Cartan matrix `!![2, -2; -1, 2] = cartanB2ᵀ` (determinant `2`). -/
abbrev cartanC2 : M := !![2, -2; -1, 2]

/-- The `G₂` Cartan matrix `!![2, -1; -3, 2]` (determinant `1`). -/
abbrev cartanG2 : M := !![2, -1; -3, 2]

/-- The reducible `A₁ × A₁` Cartan matrix `!![2, 0; 0, 2]` (obstruction witness). -/
abbrev cartanA1A1 : M := !![2, 0; 0, 2]

/-- Exact Smith pin for the `A₂` Cartan matrix with invariant factor `3`. -/
theorem cartanA2_pin : pin !![0, -1; 1, 2] cartanA2 !![1, 2; 0, 1] 3 := by
  unfold pin cartanA2; decide +kernel

/-- Exact Smith pin for the `B₂` Cartan matrix with invariant factor `2`. -/
theorem cartanB2_pin : pin !![1, 0; 2, 1] cartanB2 !![0, 1; -1, 2] 2 := by
  unfold pin cartanB2; decide +kernel

/-- Exact Smith pin for the `C₂` Cartan matrix with invariant factor `2`, derived via
transpose duality from `cartanB2_pin`. -/
theorem cartanC2_pin : pin !![0, -1; 1, 2] cartanC2 !![1, 2; 0, 1] 2 := by
  have h := pin_transpose cartanB2_pin
  have h1 : (!![0, 1; -1, 2] : M)ᵀ = !![0, -1; 1, 2] := ext_fin_two rfl rfl rfl rfl
  have h2 : cartanB2ᵀ = cartanC2 := ext_fin_two rfl rfl rfl rfl
  have h3 : (!![1, 0; 2, 1] : M)ᵀ = !![1, 2; 0, 1] := ext_fin_two rfl rfl rfl rfl
  rwa [h1, h2, h3] at h

/-- Exact Smith pin for the `G₂` Cartan matrix with invariant factor `1` (unimodular). -/
theorem cartanG2_pin : pin !![2, 1; 3, 2] cartanG2 (1 : M) 1 := by
  unfold pin cartanG2; decide +kernel

/-- Certified determinant magnitude for `A₂`. -/
theorem cartanA2_abs_det : |cartanA2.det| = 3 := by
  simpa only [abs_of_nonneg (by decide : (0 : ℤ) ≤ 3)] using abs_det_eq_abs_of_pin cartanA2_pin

/-- Certified primitivity for `A₂`. -/
theorem cartanA2_primitive : ∀ d : ℤ, (∀ i j, d ∣ cartanA2 i j) → d ∣ 1 :=
  fun _ hd => dvd_one_of_pin cartanA2_pin hd

/-- Certified determinant magnitude for `B₂`. -/
theorem cartanB2_abs_det : |cartanB2.det| = 2 := by
  simpa only [abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] using abs_det_eq_abs_of_pin cartanB2_pin

/-- Certified primitivity for `B₂`. -/
theorem cartanB2_primitive : ∀ d : ℤ, (∀ i j, d ∣ cartanB2 i j) → d ∣ 1 :=
  fun _ hd => dvd_one_of_pin cartanB2_pin hd

/-- Certified determinant magnitude for `C₂`. -/
theorem cartanC2_abs_det : |cartanC2.det| = 2 := by
  simpa only [abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] using abs_det_eq_abs_of_pin cartanC2_pin

/-- Certified primitivity for `C₂`. -/
theorem cartanC2_primitive : ∀ d : ℤ, (∀ i j, d ∣ cartanC2 i j) → d ∣ 1 :=
  fun _ hd => dvd_one_of_pin cartanC2_pin hd

/-- Certified determinant magnitude for `G₂`. -/
theorem cartanG2_abs_det : |cartanG2.det| = 1 := by
  simpa only [abs_of_nonneg (by decide : (0 : ℤ) ≤ 1)] using abs_det_eq_abs_of_pin cartanG2_pin

/-- Certified primitivity for `G₂`. -/
theorem cartanG2_primitive : ∀ d : ℤ, (∀ i j, d ∣ cartanG2 i j) → d ∣ 1 :=
  fun _ hd => dvd_one_of_pin cartanG2_pin hd

/-- Obstruction witness: the reducible rank-2 Cartan matrix `A₁ × A₁ = !![2, 0; 0, 2]`
admits no Smith pin because `2` divides all four entries. -/
theorem cartanA1A1_not_pin : ¬ ∃ u v n, pin u cartanA1A1 v n := by
  apply not_pin_of_common_divisor (d := 2) (by decide)
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end StacksFrontier.Examples.MonomialSmithPins
