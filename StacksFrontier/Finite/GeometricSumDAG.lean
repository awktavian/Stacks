module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace StacksFrontier.FiniteCounting

variable {R : Type*} [Semiring R]

/-- A geometric block retains the next power and the sum before that power. -/
def geometricBlock (x : R) (n : ℕ) : R × R :=
  (x ^ n, ∑ k ∈ Finset.range n, x ^ k)

/-- Concatenate disjoint blocks using a shared shift and no division. -/
def concatBlock (a b : R × R) : R × R :=
  (a.1 * b.1, a.2 + a.1 * b.2)

theorem geometricBlock_concat (x : R) (m n : ℕ) :
    concatBlock (geometricBlock x m) (geometricBlock x n) = geometricBlock x (m+n) := by
  unfold concatBlock geometricBlock
  apply Prod.ext
  · exact (pow_add x m n).symm
  · simp only [Finset.sum_range_add, Finset.mul_sum, pow_add]

theorem concatBlock_assoc (a b c : R × R) :
    concatBlock (concatBlock a b) c = concatBlock a (concatBlock b c) := by
  simp [concatBlock, mul_assoc, mul_add, add_assoc]

/-- Even prefix extension: 2 multiplication gates and 1 addition gate. -/
theorem geometricBlock_double (x : R) (n : ℕ) :
    geometricBlock x (n+n) =
      ((geometricBlock x n).1 * (geometricBlock x n).1,
       (geometricBlock x n).2 + (geometricBlock x n).1 * (geometricBlock x n).2) :=
  (geometricBlock_concat x n n).symm

/-- Appending the odd digit after doubling uses 1 multiplication and 1 addition. -/
theorem geometricBlock_add_one (x : R) (n : ℕ) :
    geometricBlock x (n+1) =
      ((geometricBlock x n).1 * x, (geometricBlock x n).2 + (geometricBlock x n).1) := by
  rw [← geometricBlock_concat]
  simp [concatBlock, geometricBlock]

#print axioms geometricBlock_concat
#print axioms concatBlock_assoc
#print axioms geometricBlock_double
#print axioms geometricBlock_add_one

end StacksFrontier.FiniteCounting
