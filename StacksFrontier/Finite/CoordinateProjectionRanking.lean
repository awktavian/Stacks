module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring

/-!
# Exact coordinate distance certificates

All computations are rational, with arbitrary finite kept and tail index sets.
An external basis change needs its own isometry certificate; nothing here
asserts that a floating-point PCA basis preserves distance.
-/

open scoped BigOperators
namespace StacksFrontier.Finite.CoordinateProjectionRanking

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Squared Euclidean distance in named rational coordinates. -/
public def distanceSq (x y : I → ℚ) : ℚ := ∑ i, (x i - y i)^2

/-- Exact split, with no independence or statistical assumption. -/
public theorem distanceSq_split (x y : I ⊕ J → ℚ) :
    distanceSq x y =
      distanceSq (x ∘ Sum.inl) (y ∘ Sum.inl) + distanceSq (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  exact Fintype.sum_sum_type _

/-- Pythagoras for rational vectors with a certified vanishing mixed term. -/
public theorem orthogonal_energy (x y : I → ℚ) (h : ∑ i, x i * y i = 0) :
    distanceSq (fun i => x i + y i) 0 = distanceSq x 0 + distanceSq y 0 := by
  simp only [distanceSq, Pi.zero_apply, sub_zero]
  have step (i : I) : (x i + y i)^2 = x i^2 + y i^2 + 2 * (x i * y i) := by ring
  simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]

/-- Interval separation certifies a strict nearest-candidate ordering, even if the
actual tail energies are not known. Only the relevant upper and lower bounds enter. -/
public theorem rank_of_tail_bounds (q a b : I ⊕ J → ℚ) (upper lower : ℚ)
    (ha : distanceSq (q ∘ Sum.inr) (a ∘ Sum.inr) ≤ upper)
    (hb : lower ≤ distanceSq (q ∘ Sum.inr) (b ∘ Sum.inr))
    (sep : distanceSq (q ∘ Sum.inl) (a ∘ Sum.inl) + upper <
      distanceSq (q ∘ Sum.inl) (b ∘ Sum.inl) + lower) :
    distanceSq q a < distanceSq q b := by
  rw [distanceSq_split q a, distanceSq_split q b]
  calc
    distanceSq (q ∘ Sum.inl) (a ∘ Sum.inl) + distanceSq (q ∘ Sum.inr) (a ∘ Sum.inr)
        ≤ distanceSq (q ∘ Sum.inl) (a ∘ Sum.inl) + upper := add_le_add (le_refl _) ha
    _ < distanceSq (q ∘ Sum.inl) (b ∘ Sum.inl) + lower := sep
    _ ≤ distanceSq (q ∘ Sum.inl) (b ∘ Sum.inl) + distanceSq (q ∘ Sum.inr) (b ∘ Sum.inr) :=
      add_le_add (le_refl _) hb

/-- The nominal last 886 coordinates can completely hide unit exact distance. -/
public theorem first_ten_collision :
    ∃ x y : Fin 10 ⊕ Fin 886 → ℚ, (x ∘ Sum.inl) = (y ∘ Sum.inl) ∧ distanceSq x y = 1 := by
  let tail : Fin 886 → ℚ := fun j => if j = 0 then 1 else 0
  let y : Fin 10 ⊕ Fin 886 → ℚ := Sum.elim 0 tail
  refine ⟨0, y, rfl, ?_⟩
  rw [distanceSq_split]
  simp [distanceSq, y, tail, Finset.sum_ite_eq']

/-- Exact exchange certificate for selecting highest weights among unrotated
coordinate subsets. Common coordinates cancel and ties are admitted. -/
public theorem max_weight_of_threshold {T : Type*} [DecidableEq T]
    (A B : Finset T) (w : T → ℚ) (threshold : ℚ) (same : A.card = B.card)
    (high : ∀ i ∈ A \ B, threshold ≤ w i)
    (low : ∀ i ∈ B \ A, w i ≤ threshold) :
    (∑ i ∈ B, w i) ≤ ∑ i ∈ A, w i := by
  have count := (Finset.card_sdiff_eq_card_sdiff_iff (s := B) (t := A)).2 same.symm
  have hlow : (∑ i ∈ B \ A, w i) ≤ ∑ _i ∈ B \ A, threshold := Finset.sum_le_sum low
  have hhigh : (∑ _i ∈ A \ B, threshold) ≤ ∑ i ∈ A \ B, w i := Finset.sum_le_sum high
  have const : (∑ _i ∈ B \ A, threshold) = ∑ _i ∈ A \ B, threshold := by
    simp only [Finset.sum_const, count]
  have rest := hlow.trans (const.le.trans hhigh)
  rw [← Finset.sum_inter_add_sum_sdiff B A w, ← Finset.sum_inter_add_sum_sdiff A B w,
    Finset.inter_comm B A]
  exact add_le_add (le_refl _) rest

end StacksFrontier.Finite.CoordinateProjectionRanking

#print axioms StacksFrontier.Finite.CoordinateProjectionRanking.distanceSq_split
#print axioms StacksFrontier.Finite.CoordinateProjectionRanking.orthogonal_energy
#print axioms StacksFrontier.Finite.CoordinateProjectionRanking.rank_of_tail_bounds
#print axioms StacksFrontier.Finite.CoordinateProjectionRanking.first_ten_collision
#print axioms StacksFrontier.Finite.CoordinateProjectionRanking.max_weight_of_threshold
