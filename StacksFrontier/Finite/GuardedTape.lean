module

public import StacksFrontier.Finite.PersistentLabelSeam
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

public section

namespace StacksFrontier.FiniteCounting

variable {I A : Type*}

/-- Coordinatewise bounded-error tape readout, with independent admissible error
sets per cell (no probabilistic independence is assumed). -/
def tapeGuard (center : A → ℝ) (δ : ℝ) (word : I → A) (read : I → ℝ) : Prop :=
  ∀ i, |center (word i) - read i| ≤ δ

/-- Two tapes are confusable iff every coordinate is confusable. -/
theorem tape_guard_overlap (center : A → ℝ) (δ : ℝ) (x y : I → A) :
    (∃ r, tapeGuard center δ x r ∧ tapeGuard center δ y r) ↔
      ∀ i, |center (x i) - center (y i)| ≤ 2*δ := by
  classical
  constructor
  · rintro ⟨r,hx,hy⟩ i
    exact (guard_overlap_iff ..).mp ⟨r i,hx i,hy i⟩
  · intro h
    have hi : ∀ i, ∃ z : ℝ, |center (x i) - z| ≤ δ ∧ |center (y i) - z| ≤ δ :=
      fun i => (guard_overlap_iff ..).mpr (h i)
    exact ⟨fun i => Classical.choose (hi i),
      fun i => (Classical.choose_spec (hi i)).1, fun i => (Classical.choose_spec (hi i)).2⟩

/-- Strong per-letter separation lifts to exact decoding of arbitrary words. -/
theorem guard_decodes_every_word (center : A → ℝ) (δ : ℝ)
    (h : ∀ a b, a ≠ b → 2*δ < |center a - center b|) :
    admitsDecoder (tapeGuard (I := I) center δ) := by
  apply (admitsDecoder_iff_unique _).mpr
  intro x y r hx hy
  have hi := (tape_guard_overlap center δ x y).mp ⟨r,hx,hy⟩
  funext i
  by_contra hne
  exact (not_le_of_gt (h _ _ hne)) (hi i)

/-- A complete tape of n cells over M letters has exactly M^n words. -/
theorem finite_tape_card [Fintype A] (n : ℕ) :
    Fintype.card (Fin n → A) = (Fintype.card A)^n := by
  exact Fintype.card_pi_const A n

/-- Full unrestricted tape capacity requires the guard on each letter
whenever at least one coordinate is present. -/
theorem complete_tape_decodes_iff [Nonempty I] (center : A → ℝ) (δ : ℝ) :
    admitsDecoder (tapeGuard (I := I) center δ) ↔
      ∀ a b, a ≠ b → 2*δ < |center a - center b| := by
  constructor
  · intro hd a b hne
    apply lt_of_not_ge
    intro h
    obtain ⟨r, ha, hb⟩ := (tape_guard_overlap center δ
      (fun _ : I => a) (fun _ : I => b)).mpr (fun _ => h)
    have he := (admitsDecoder_iff_unique _).mp hd _ _ r ha hb
    obtain ⟨i⟩ := ‹Nonempty I›
    exact hne (congrFun he i)
  · exact guard_decodes_every_word center δ

#print axioms complete_tape_decodes_iff
#print axioms tape_guard_overlap
#print axioms guard_decodes_every_word
#print axioms finite_tape_card

end StacksFrontier.FiniteCounting
