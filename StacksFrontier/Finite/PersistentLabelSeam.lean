module

public import StacksFrontier.Finite.GuardedLabelCapacity

public section

namespace StacksFrontier.FiniteCounting

variable {ID C R : Type*}

/-- The observation includes the chart tag; one persistent ID may have many local images. -/
def admitsDecoder (obs : ID → R → Prop) : Prop :=
  ∃ decode : R → Option ID, ∀ i t, obs i t → decode t = some i

theorem admitsDecoder_iff_unique (obs : ID → R → Prop) :
    admitsDecoder obs ↔ ∀ i j t, obs i t → obs j t → i = j := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ i j t hi hj
    exact Option.some.inj ((hd i t hi).symm.trans (hd j t hj))
  · intro h
    let decode : R → Option ID := fun t =>
      if h : ∃ i, obs i t then some (Classical.choose h) else none
    refine ⟨decode, ?_⟩
    intro i t hi
    have he : ∃ i, obs i t := ⟨i, hi⟩
    have hId := h (Classical.choose he) i t (Classical.choose_spec he) hi
    simp [decode, he, hId]

def taggedGuard (active : ID → C → Prop) (center : ID → C → ℝ) (δ : ℝ) :
    ID → (C × ℝ) → Prop :=
  fun i t => active i t.1 ∧ |center i t.1 - t.2| ≤ δ

/-- A decoder with the chart tag exists iff each actual observation chart
separates any distinct active persistent IDs by more than its closed-noise guard. -/
theorem taggedGuard_iff (active : ID → C → Prop) (center : ID → C → ℝ) (δ : ℝ) :
    admitsDecoder (taggedGuard active center δ) ↔
      ∀ i j c, i ≠ j → active i c → active j c → 2*δ < |center i c - center j c| := by
  rw [admitsDecoder_iff_unique]
  constructor
  · intro h i j c hne hi hj
    apply lt_of_not_ge
    intro hb
    obtain ⟨t, hti, htj⟩ := (guard_overlap_iff ..).mpr hb
    exact hne (h i j (c,t) ⟨hi, hti⟩ ⟨hj, htj⟩)
  · intro h i j t hi hj
    by_contra hne
    have hs := h i j t.1 hne hi.1 hj.1
    exact (not_le_of_gt hs) ((guard_overlap_iff ..).mp ⟨t.2, hi.2, hj.2⟩)

/-- Losing the chart tag can merge two IDs with coincident local readings. -/
theorem erasedChart_obstruction (obs : ID → (C × R) → Prop) {i j : ID} (hne : i ≠ j)
    {c d : C} {t : R} (hi : obs i (c,t)) (hj : obs j (d,t)) :
    ¬ admitsDecoder (fun i t => ∃ c, obs i (c,t)) := by
  rw [admitsDecoder_iff_unique]
  intro h
  exact hne (h i j t ⟨c,hi⟩ ⟨d,hj⟩)

#print axioms admitsDecoder_iff_unique
#print axioms taggedGuard_iff
#print axioms erasedChart_obstruction

end StacksFrontier.FiniteCounting
