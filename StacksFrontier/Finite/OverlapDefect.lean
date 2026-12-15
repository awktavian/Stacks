import Mathlib.Tactic.Group

namespace StacksFrontier.FiniteCounting

variable {I G : Type*} [Group G]

/-- With arrows acting on the left, the defect is a loop at its first vertex. -/
def overlapDefect (g : I → I → G) (i j k : I) : G :=
  (g i k)⁻¹ * g j k * g i j

/-- Change the frames at the source and target of each arrow. -/
def changeFrames (u : I → G) (g : I → I → G) (i j : I) : G :=
  u j * g i j * (u i)⁻¹

theorem overlapDefect_changeFrames (u : I → G) (g : I → I → G) (i j k : I) :
    overlapDefect (changeFrames u g) i j k = u i * overlapDefect g i j k * (u i)⁻¹ := by
  unfold overlapDefect changeFrames
  group

theorem overlapDefect_eq_one_iff (g : I → I → G) (i j k : I) :
    overlapDefect g i j k = 1 ↔ g j k * g i j = g i k := by
  unfold overlapDefect
  rw [mul_assoc, inv_mul_eq_one]
  exact eq_comm

/-- Transport the defect on the far face back to the first vertex before multiplying. -/
theorem overlapDefect_tetrahedron (g : I → I → G) (i j k l : I) :
    overlapDefect g i k l * overlapDefect g i j k =
      overlapDefect g i j l * ((g i j)⁻¹ * overlapDefect g j k l * g i j) := by
  unfold overlapDefect
  group

/-- On a complete overlap, repair all arrows from one anchor. -/
def anchorRepair (g : I → I → G) (a i j : I) : G :=
  g a j * (g a i)⁻¹

theorem anchorRepair_exact (g : I → I → G) (a i j k : I) :
    overlapDefect (anchorRepair g a) i j k = 1 := by
  unfold overlapDefect anchorRepair
  group

theorem anchorRepair_agrees_iff (g : I → I → G) (a i j : I) :
    anchorRepair g a i j = g i j ↔ overlapDefect g a i j = 1 := by
  rw [overlapDefect_eq_one_iff]
  unfold anchorRepair
  constructor <;> intro h
  · rw [← h]
    group
  · rw [← h]
    group

#print axioms overlapDefect_changeFrames
#print axioms overlapDefect_eq_one_iff
#print axioms overlapDefect_tetrahedron
#print axioms anchorRepair_exact
#print axioms anchorRepair_agrees_iff
end StacksFrontier.FiniteCounting
