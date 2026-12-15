module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

/-- Under adversarial error δ, two real centers have a common reading iff their
distance is at most 2δ. Closed error intervals include the equality case. -/
theorem guard_overlap_iff (a b δ : ℝ) :
    (∃ t : ℝ, |a-t| ≤ δ ∧ |b-t| ≤ δ) ↔ |a-b| ≤ 2*δ := by
  constructor
  · rintro ⟨t, ha, hb⟩
    rw [abs_le] at *
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro h
    rw [abs_le] at h
    refine ⟨(a+b)/2, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]

/-- If n adjacent pairs are safely separated, the endpoints must span more than
2*n*δ. Thus M = n+1 centers in width W require 2δ(M−1)<W for M≥2. -/
theorem guard_span (x : ℕ → ℝ) (δ : ℝ) (n : ℕ) (hn : 0 < n)
    (hg : ∀ i < n, 2*δ < x (i+1) - x i) :
    2*δ*(n : ℝ) < x n - x 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := hg n (by omega)
    rw [Nat.cast_succ]
    by_cases h : n = 0
    · subst n
      simpa using hs
    · have hh := ih (Nat.pos_of_ne_zero h) (fun i hi => hg i (by omega))
      nlinarith [hh, hs]

/-- Equally spaced centers attain the exact spacing upper bound W / n. -/
theorem uniform_guard_attains (a step : ℝ) (n : ℕ) :
    (a + ((n : ℝ) + 1) * step) - (a + (n : ℝ) * step) = step := by
  ring

/-- Uniform n+1 placements meet strict adjacent separation iff the width
exceeds the total guard span. -/
theorem uniform_guard_exact (n : ℕ) (hn : 0 < n) (W δ : ℝ) :
    2*δ < W/(n : ℝ) ↔ 2*δ*(n : ℝ) < W :=
  lt_div_iff₀ (by exact_mod_cast hn)

/-- Two IID draws self-collide with the square of a bucket's mass.
Merging two decoding buckets increases the collision probability by this term. -/
theorem merge_pair_collision_cost (a b : ℝ) :
    (a+b)^2 - (a^2+b^2) = 2*a*b := by ring

#print axioms merge_pair_collision_cost
#print axioms guard_overlap_iff
#print axioms guard_span
#print axioms uniform_guard_attains
#print axioms uniform_guard_exact

end StacksFrontier.FiniteCounting
