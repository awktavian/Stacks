module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fin.Basic

public section

namespace StacksFrontier.FiniteCounting

variable {A B : Type*}

/-- The forward barrier test: each legal step preserves the chosen side. -/
theorem reachability_preserves_side (R : A → A → Prop) (side : A → Prop)
    (closed : ∀ ⦃x y⦄, R x y → side x → side y)
    {a b : A} (p : Relation.ReflTransGen R a b) (h : side a) : side b := by
  induction p with
  | refl => exact h
  | tail _ edge ih => exact closed edge ih

/-- Project a real move path to its visible boundary path. -/
theorem project_move_path (q : A → B) (R : A → A → Prop) (S : B → B → Prop)
    (h : ∀ ⦃x y⦄, R x y → S (q x) (q y))
    {a b : A} (p : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen S (q a) (q b) := by
  induction p with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (h edge)

/-- If every abstract move lifts from every representative of its source,
a path can be lifted starting at the actual state, not just at some representative. -/
theorem lift_move_path (q : A → B) (R : A → A → Prop) (S : B → B → Prop)
    (lift : ∀ (a : A) (b : B), S (q a) b → ∃ a', R a a' ∧ q a' = b)
    {a : A} {b : B} (p : Relation.ReflTransGen S (q a) b) :
    ∃ a', Relation.ReflTransGen R a a' ∧ q a' = b := by
  induction p with
  | refl => exact ⟨a, .refl, rfl⟩
  | tail _ edge ih =>
    obtain ⟨x, hx, hq⟩ := ih
    rw [← hq] at edge
    obtain ⟨y, he, hy⟩ := lift x _ edge
    exact ⟨y, hx.tail he, hy⟩

/-- A minimal two-edge example. The middle visible state has two incompatible lifts. -/
def phantomMove (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)

def phantomView (a : Fin 4) : Fin 3 := if a = 0 then 0 else if a = 3 then 2 else 1

def visibleMove (q : A → B) (R : A → A → Prop) (x y : B) : Prop :=
  ∃ a b, q a = x ∧ q b = y ∧ R a b

theorem phantom_path_visible :
    Relation.ReflTransGen (visibleMove phantomView phantomMove) 0 2 := by
  apply Relation.ReflTransGen.tail (b := 1)
  · exact Relation.ReflTransGen.single ⟨0, 1, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨2, 3, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem phantom_path_not_lifted : ¬ Relation.ReflTransGen phantomMove 0 3 := by
  intro h
  have h' := reachability_preserves_side phantomMove (fun i => i = 0 ∨ i = 1)
    (by
      intro x y he hs
      rcases he with he | he
      · exact Or.inr he.2
      · rw [he.1] at hs
        exact (show ¬ (2 : Fin 4) = 0 ∧ ¬ (2 : Fin 4) = 1 by decide).elim
          (fun h0 h1 => False.elim (hs.elim h0 h1))) h (Or.inl rfl)
  exact (by decide : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1)) h'

#print axioms reachability_preserves_side
#print axioms project_move_path
#print axioms lift_move_path
#print axioms phantom_path_visible
#print axioms phantom_path_not_lifted

end StacksFrontier.FiniteCounting
