module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite sheet transfer

For the split finite cover `B × S → B`, pullback replicates each base signal
and transfer sums along the sheets. Invertible sheet degree gives a projector
whose fixed points descend and whose kernel consists of zero-sum sheet
contrasts. This is not the Reynolds operator for a given group action and
does not claim a continuum Hodge or branched-cover transfer theorem.
-/

@[expose] public section

open scoped BigOperators
namespace StacksFrontier.Examples.FiniteSheetTransfer
variable {B S K : Type*} [Fintype S] [Field K]

def pull (f : B → K) : B × S → K := fun x => f x.1

def push (u : B × S → K) : B → K := fun b => ∑ s : S, u (b, s)

theorem push_pull (f : B → K) :
    push (S := S) (pull (S := S) f) = fun b => (Fintype.card S : K) * f b := by
  funext b
  simp [push, pull, nsmul_eq_mul]

def avg (u : B × S → K) : B → K := fun b => (Fintype.card S : K)⁻¹ * push u b

def project (u : B × S → K) : B × S → K := pull (avg u)

theorem avg_pull (hn : (Fintype.card S : K) ≠ 0) (f : B → K) :
    avg (S := S) (pull (S := S) f) = f := by
  funext b
  unfold avg
  rw [push_pull]
  simp [hn]

theorem project_idempotent (hn : (Fintype.card S : K) ≠ 0) (u : B × S → K) :
    project (project u) = project u := by
  change pull (avg (pull (avg u))) = pull (avg u)
  rw [avg_pull hn]

theorem project_fixed_iff_descends (hn : (Fintype.card S : K) ≠ 0) (u : B × S → K) :
    project u = u ↔ ∃ f : B → K, u = pull (S := S) f := by
  constructor
  · intro h
    exact ⟨avg u, h.symm⟩
  · rintro ⟨f, rfl⟩
    unfold project
    rw [avg_pull hn]

theorem project_blind_iff_zero_sheet_sum (hn : (Fintype.card S : K) ≠ 0)
    [Nonempty S] (u : B × S → K) :
    project u = 0 ↔ push u = 0 := by
  constructor
  · intro hz
    funext b
    obtain ⟨s⟩ := ‹Nonempty S›
    have h := congrFun hz (b, s)
    change (Fintype.card S : K)⁻¹ * push u b = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn)
  · intro hz
    funext x
    change (Fintype.card S : K)⁻¹ * push u x.1 = 0
    simp [hz]

#print axioms project_fixed_iff_descends
#print axioms project_blind_iff_zero_sheet_sum
#print axioms push_pull
#print axioms avg_pull
#print axioms project_idempotent
end StacksFrontier.Examples.FiniteSheetTransfer
