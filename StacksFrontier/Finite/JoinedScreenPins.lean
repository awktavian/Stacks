module

public import Mathlib.Data.Set.Image
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-! Screens act on the *same marked witness*. Project away the witness only
after joining the screens. Consistency, determining a target, and exact
reconstruction of the entire state are different conditions. -/
@[expose] public section

namespace StacksFrontier.Finite.JoinedScreenPins

variable {X Y : Type*}

/-- Candidates remaining after imposing all listed predicates. -/
def survivors (base : Set X) (screens : List (X → Prop)) : Set X :=
  {x | x ∈ base ∧ ∀ P ∈ screens, P x}

theorem survivors_append (base : Set X) (ps qs : List (X → Prop)) :
    survivors base (ps ++ qs) = survivors (survivors base ps) qs := by
  ext x
  simp only [survivors, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨h, hAll⟩
    exact ⟨⟨h, fun P hp => hAll P (Or.inl hp)⟩, fun P hp => hAll P (Or.inr hp)⟩
  · rintro ⟨⟨h, hp⟩, hq⟩
    exact ⟨h, fun P hmem => hmem.elim (hp P) (hq P)⟩

theorem survivors_mono {base base' : Set X} {ps qs : List (X → Prop)}
    (hb : base ⊆ base') (hs : ∀ P ∈ ps, P ∈ qs) :
    survivors base qs ⊆ survivors base' ps :=
  fun _ hx => ⟨hb hx.1, fun P hp => hx.2 P (hs P hp)⟩

/-- A pin is an inhabited fiber on which the declared target is constant;
an empty fiber never certifies a value. -/
def Pins (target : X → Y) (S : Set X) (y : Y) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, target x = y

theorem pins_iff_image_singleton (target : X → Y) (S : Set X) (y : Y) :
    Pins target S y ↔ target '' S = {y} := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Set.mem_singleton_iff.mpr (h u hu)
    · intro hz
      exact ⟨x, hx, (h x hx).trans (Set.mem_singleton_iff.mp hz).symm⟩
  · intro h
    have hy : y ∈ target '' S := by rw [h]; exact Set.mem_singleton y
    obtain ⟨x, hx, _⟩ := hy
    refine ⟨⟨x, hx⟩, fun u hu => Set.mem_singleton_iff.mp ?_⟩
    rw [← h]
    exact ⟨u, hu, rfl⟩

theorem pins_refine {target : X → Y} {S T : Set X} {y : Y}
    (h : Pins target S y) (hsub : T ⊆ S) (ht : T.Nonempty) :
    Pins target T y :=
  ⟨ht, fun x hx => h.2 x (hsub hx)⟩

/-- Projection before a join gives only an outer approximation. -/
theorem image_join_subset (target : X → Y) (S T : Set X) :
    target '' (S ∩ T) ⊆ (target '' S) ∩ (target '' T) :=
  fun _ ⟨x, hx, he⟩ => ⟨⟨x, hx.1, he⟩, ⟨x, hx.2, he⟩⟩

/-- Exact boundary: separate witnesses over the same readout can be
glued iff there is a *joint* witness over that readout. -/
theorem image_join_eq_iff (target : X → Y) (S T : Set X) :
    target '' (S ∩ T) = (target '' S) ∩ (target '' T) ↔
      ∀ x ∈ S, ∀ z ∈ T, target x = target z →
        ∃ w ∈ S ∩ T, target w = target x := by
  constructor
  · intro h x hx z hz he
    have hm : target x ∈ (target '' S) ∩ (target '' T) :=
      ⟨⟨x, hx, rfl⟩, ⟨z, hz, he.symm⟩⟩
    rw [← h] at hm
    exact hm
  · intro h
    refine Set.Subset.antisymm (image_join_subset target S T) ?_
    rintro y ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
    obtain ⟨w, hw, hwx⟩ := h x hx z hz (hxy.trans hzy.symm)
    exact ⟨w, hw, hwx.trans hxy⟩

/-- Injectivity is sufficient to make every same-readout join exact. -/
theorem image_join_of_injective (target : X → Y) (h : Function.Injective target)
    (S T : Set X) : target '' (S ∩ T) = (target '' S) ∩ (target '' T) := by
  apply (image_join_eq_iff target S T).mpr
  intro x hx z hz he
  exact ⟨x, ⟨hx, h he ▸ hz⟩, rfl⟩

/-- NPNEP voltage fixture: different route residues pass different projections. -/
theorem separate_residues_do_not_glue :
    (∃ r : ℕ, (r = 2 ∨ r = 3) ∧ r % 2 ≠ 0) ∧
    (∃ r : ℕ, (r = 2 ∨ r = 3) ∧ r % 3 ≠ 0) ∧
    ¬ (∃ r : ℕ, (r = 2 ∨ r = 3) ∧ r % 2 ≠ 0 ∧ r % 3 ≠ 0) := by
  refine ⟨⟨3, Or.inr rfl, by decide⟩, ⟨2, Or.inl rfl, by decide⟩, ?_⟩
  rintro ⟨r, hr, h₂, h₃⟩
  rcases hr with rfl | rfl
  · exact h₂ rfl
  · exact h₃ rfl

#print axioms survivors_append
#print axioms survivors_mono
#print axioms pins_iff_image_singleton
#print axioms pins_refine
#print axioms image_join_subset
#print axioms image_join_eq_iff
#print axioms image_join_of_injective
#print axioms separate_residues_do_not_glue

end StacksFrontier.Finite.JoinedScreenPins
