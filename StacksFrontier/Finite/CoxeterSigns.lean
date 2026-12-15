module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

public section

namespace StacksFrontier.FiniteCounting

abbrev Sign := ZMod 2

def signRelation (m : ℕ) (a b : Sign) : Prop := m • (a+b) = 0

theorem coxeter_three_sign {a b : Sign} : signRelation 3 a b ↔ a = b := by
  unfold signRelation
  fin_cases a <;> fin_cases b <;>
    first | (exact ⟨fun _ => rfl, fun _ => by decide⟩) |
      (exact ⟨fun h => False.elim ((by decide : ¬ (3 • (_ + _) = (0 : Sign))) h),
        fun h => by cases congrArg Fin.val h⟩)

theorem coxeter_six_sign (a b : Sign) : signRelation 6 a b := by
  unfold signRelation
  fin_cases a <;> fin_cases b <;> decide

theorem coxeter_two_sign (a b : Sign) : signRelation 2 a b := by
  unfold signRelation
  fin_cases a <;> fin_cases b <;> decide

/-- Standard E8 diagram: a chain 0--...--6, and node 7 attached to 2.
All displayed edges have Coxeter exponent 3; nonedges have exponent 2. -/
def e8SignRelations (s : Fin 8 → Sign) : Prop :=
  signRelation 3 (s 0) (s 1) ∧ signRelation 3 (s 1) (s 2) ∧
  signRelation 3 (s 2) (s 3) ∧ signRelation 3 (s 3) (s 4) ∧
  signRelation 3 (s 4) (s 5) ∧ signRelation 3 (s 5) (s 6) ∧
  signRelation 3 (s 2) (s 7)

theorem e8_sign_assignments (s : Fin 8 → Sign) :
    e8SignRelations s ↔ ∀ i, s i = s 0 := by
  simp only [e8SignRelations, coxeter_three_sign]
  constructor
  · rintro ⟨h01,h12,h23,h34,h45,h56,h27⟩ i
    fin_cases i <;> first | rfl | (solve | exact h01.symm | exact (h01.trans h12).symm |
      exact (h01.trans (h12.trans h23)).symm | exact (h01.trans (h12.trans (h23.trans h34))).symm |
      exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm |
      exact (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).symm |
      exact (h01.trans (h12.trans h27)).symm)
  · intro h
    simp [h]

theorem g2_sign_independent (s : Fin 2 → Sign) : signRelation 6 (s 0) (s 1) :=
  coxeter_six_sign _ _

#print axioms coxeter_three_sign
#print axioms coxeter_six_sign
#print axioms coxeter_two_sign
#print axioms e8_sign_assignments
#print axioms g2_sign_independent

end StacksFrontier.FiniteCounting
