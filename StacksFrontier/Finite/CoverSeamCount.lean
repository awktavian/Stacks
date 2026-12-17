import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace StacksFrontier.FiniteCounting

variable {X : Type*}

/-- Pair incidence reports separated by a disjoint two-tile coloring. -/
def internalPairs (pairs : Finset (X × X)) (tile : X → Bool) : Finset (X × X) :=
  pairs.filter (fun p => tile p.1 = tile p.2)

/-- Pair incidence reports crossing a seam. -/
def seamPairs (pairs : Finset (X × X)) (tile : X → Bool) : Finset (X × X) :=
  pairs.filter (fun p => tile p.1 ≠ tile p.2)

theorem internal_add_seam (pairs : Finset (X × X)) (tile : X → Bool) :
    (internalPairs pairs tile).card + (seamPairs pairs tile).card = pairs.card := by
  exact Finset.card_filter_add_card_filter_not _

theorem internal_exact_iff_no_seam (pairs : Finset (X × X)) (tile : X → Bool) :
    (internalPairs pairs tile).card = pairs.card ↔ seamPairs pairs tile = ∅ := by
  rw [← Finset.card_eq_zero]
  have h := internal_add_seam pairs tile
  omega

/-- Same point cloud and exact cover, same complete internal incidence report, different pair identities.
    The point positions can all be regarded as points of the Euclidean line. -/
theorem point_cover_blind_to_seam :
    let points : Finset ℕ := {0, 1, 3}
    let tile : ℕ → Bool := fun x => x == 1
    let yes := (points ×ˢ points).filter (fun (x, y) => x < y ∧ y = x + 1)
    let no := (points ×ˢ points).filter (fun (x, y) => x < y ∧ y = x + 2)
    internalPairs yes tile = internalPairs no tile ∧ yes.card = 1 ∧ no.card = 1 ∧
      yes ≠ no := by decide

/-- Local distance data are identical for the tiles {0,3} and a singleton,
    but their global unit-distance counts can differ when the singleton placement is lost. -/
theorem missing_placement_changes_unit_count :
    let P : Finset ℕ := {0, 1, 3}
    let Q : Finset ℕ := {0, 3, 5}
    let U := fun s : Finset ℕ => (s ×ˢ s).filter (fun (x, y) => x < y ∧ y = x + 1)
    internalPairs (U P) (fun x => x == 1) = internalPairs (U Q) (fun x => x == 5) ∧
      (U P).card = 1 ∧ (U Q).card = 0 := by decide

#print axioms internal_add_seam
#print axioms internal_exact_iff_no_seam
#print axioms point_cover_blind_to_seam
#print axioms missing_placement_changes_unit_count

end StacksFrontier.FiniteCounting
