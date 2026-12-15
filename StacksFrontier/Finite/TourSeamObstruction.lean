module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic

public section

namespace StacksFrontier.FiniteCounting

/-- A locally closed collection of ports traps every orbit started inside it. -/
theorem iterate_mem_closed_seam {X : Type*} (succ : X → X) (S : Set X)
    (closed : ∀ x ∈ S, succ x ∈ S) {x : X} (hx : x ∈ S) (n : ℕ) :
    (succ^[n]) x ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact closed _ ih

theorem closed_seam_forbids_spanning {X : Type*} (succ : X → X) (S : Set X)
    (closed : ∀ x ∈ S, succ x ∈ S) {a b : X} (ha : a ∈ S) (hb : b ∉ S) :
    ¬ ∃ n : ℕ, (succ^[n]) a = b := by
  rintro ⟨n, he⟩
  exact hb (he ▸ iterate_mem_closed_seam succ S closed ha n)

def spanningExample (x : Fin 4) : Fin 4 := x + 1

def splitExample : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

def seamTile (x : Fin 4) : Nat := x.val % 2

/-- Both seam matchings have one predecessor and successor at every vertex,
and every edge crosses between the same two tiles. -/
theorem two_matchings_same_tile_report :
    Function.Bijective spanningExample ∧ Function.Bijective splitExample ∧
    ∀ x, seamTile (spanningExample x) = seamTile (splitExample x) ∧
      seamTile (splitExample x) ≠ seamTile x := by decide

theorem first_matching_reaches_all : ∀ x : Fin 4, ∃ n : Fin 4,
    (spanningExample^[n.val]) 0 = x := by decide

theorem second_matching_not_spanning : ¬ ∃ n : ℕ, (splitExample^[n]) 0 = 2 := by
  apply closed_seam_forbids_spanning splitExample {x | x = 0 ∨ x = 1}
  · intro x hx
    rcases hx with rfl | rfl <;> decide
  · exact Or.inl rfl
  · decide

#print axioms iterate_mem_closed_seam
#print axioms closed_seam_forbids_spanning
#print axioms two_matchings_same_tile_report
#print axioms first_matching_reaches_all
#print axioms second_matching_not_spanning

end StacksFrontier.FiniteCounting
