module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Prod

/-!
# Möbius projector increments on a chain

This is the incidence difference for a finite window of a nested tower.
The ring may be noncommutative (for example a ring of endomorphisms).
Mutual annihilation is an algebraic conclusion, not a claim about
orthogonality in an unspecified metric.
-/

open scoped BigOperators
namespace StacksFrontier.Finite.MobiusProjectorIncrements

variable {R S : Type*} [Ring R] [Ring S]

/-- Both products absorb to the smaller projector, including at equality. -/
public def AbsorbingChain (p : ℕ → R) : Prop :=
  ∀ i j : ℕ, i ≤ j → p i * p j = p i ∧ p j * p i = p i

/-- The Möbius increment of adjacent cumulative projectors. -/
public def increment (p : ℕ → R) (i : ℕ) : R := p (i + 1) - p i

/-- Every shell is an idempotent in the same ambient ring. -/
public theorem increment_idempotent {p : ℕ → R} (h : AbsorbingChain p) (i : ℕ) :
    increment p i * increment p i = increment p i := by
  have hi := h i i (Nat.le_refl i)
  have hj := h (i + 1) (i + 1) (Nat.le_refl (i + 1))
  have hstep := h i (i + 1) (Nat.le_succ i)
  simp [increment, sub_mul, mul_sub, hi.1, hj.1, hstep.1, hstep.2]

/-- Distinct shells mutually annihilate; the product order is not silently commuted. -/
public theorem increments_annihilate {p : ℕ → R} (h : AbsorbingChain p)
    {i j : ℕ} (lt : i < j) :
    increment p i * increment p j = 0 ∧ increment p j * increment p i = 0 := by
  have hij := h i j (Nat.le_of_lt lt)
  have hij' := h i (j + 1) (Nat.le_succ_of_le (Nat.le_of_lt lt))
  have h'ij := h (i + 1) j lt
  have h'ij' := h (i + 1) (j + 1) (Nat.le_succ_of_le lt)
  constructor
  · simp [increment, sub_mul, mul_sub, hij.1, hij'.1, h'ij.1, h'ij'.1]
  · simp [increment, sub_mul, mul_sub, hij.2, hij'.2, h'ij.2, h'ij'.2]

/-- Reconstruction is exact even with a nonzero initial projector. -/
public theorem reconstruct (p : ℕ → R) (n : ℕ) :
    p 0 + ∑ i ∈ Finset.range n, increment p i = p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp [increment]

/-- A unital ring observation preserves both absorption and the actual shell, not just its rank. -/
public theorem transport (f : R →+* S) {p : ℕ → R} (hp : AbsorbingChain p) :
    AbsorbingChain (fun i => f (p i)) ∧
    ∀ i, increment (fun j => f (p j)) i = f (increment p i) := by
  constructor
  · intro i j hij
    obtain ⟨a, b⟩ := hp i j hij
    exact ⟨by rw [← map_mul, a], by rw [← map_mul, b]⟩
  · intro i
    exact (map_sub f _ _).symm

/-- Even commuting idempotents can have a nonidempotent difference if they are
incomparable. The two coordinate projections of the integral product ring suffice. -/
public theorem commuting_incomparable_obstruction :
    ∃ p q : ℤ × ℤ, p * p = p ∧ q * q = q ∧ p * q = q * p ∧
      (q - p) * (q - p) ≠ q - p := by
  refine ⟨(1, 0), (0, 1), by decide, by decide, by decide, by decide⟩

end StacksFrontier.Finite.MobiusProjectorIncrements

#print axioms StacksFrontier.Finite.MobiusProjectorIncrements.increment_idempotent
#print axioms StacksFrontier.Finite.MobiusProjectorIncrements.increments_annihilate
#print axioms StacksFrontier.Finite.MobiusProjectorIncrements.reconstruct
#print axioms StacksFrontier.Finite.MobiusProjectorIncrements.transport
#print axioms StacksFrontier.Finite.MobiusProjectorIncrements.commuting_incomparable_obstruction
