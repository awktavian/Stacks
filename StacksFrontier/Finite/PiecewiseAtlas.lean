module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

noncomputable def glueAt (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then f x else g x

theorem glueAt_left {c x : ℝ} {f g : ℝ → ℝ} (h : x ≤ c) :
    glueAt c f g x = f x := by simp [glueAt, h]

theorem glueAt_right {c x : ℝ} {f g : ℝ → ℝ} (h : c ≤ x) (hs : f c = g c) :
    glueAt c f g x = g x := by
  rcases h.eq_or_lt with rfl | h
  · simp [glueAt, hs]
  · simp [glueAt, not_le.mpr h]

/-- Closed adjacent charts glue continuously exactly as enabled by their common seam. -/
theorem glueAt_continuous (c : ℝ) (f g : ℝ → ℝ) (hs : f c = g c)
    (hf : ContinuousOn f (Set.Iic c)) (hg : ContinuousOn g (Set.Ici c)) :
    Continuous (glueAt c f g) := by
  rw [← continuousOn_univ, ← (Set.Iic_union_Ici : Set.Iic c ∪ Set.Ici c = Set.univ)]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · exact hf.congr (fun _ hx => glueAt_left hx)
  · exact hg.congr (fun _ hx => glueAt_right hx hs)

/-- The gluing has the same gain as its two half-line charts, not their sum. -/
theorem glueAt_abs_lipschitz (c L : ℝ) (f g : ℝ → ℝ) (hs : f c = g c)
    (hf : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L * |x-y|)
    (hg : ∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L * |x-y|) :
    ∀ x y, |glueAt c f g x - glueAt c f g y| ≤ L * |x-y| := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (glueAt c f g x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  by_cases hy : y ≤ c
  · rw [glueAt_left (hxy.trans hy), glueAt_left hy]
    exact hf x y (hxy.trans hy) hy
  by_cases hx : c ≤ x
  · rw [glueAt_right hx hs, glueAt_right (hx.trans hxy) hs]
    exact hg x y hx (hx.trans hxy)
  have hxc := le_of_not_ge hx
  have hcy := le_of_not_ge hy
  rw [glueAt_left hxc, glueAt_right hcy hs]
  calc
    |f x - g y| = |(f x - f c) + (g c - g y)| := by rw [← hs]; congr 1; ring
    _ ≤ |f x - f c| + |g c - g y| := abs_add_le .. 
    _ ≤ L * |x - c| + L * |c - y| :=
      add_le_add (hf x c hxc le_rfl) (hg c y le_rfl hcy)
    _ = L * |x - y| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; ring

theorem glueAt_error (c : ℝ) (f g target : ℝ → ℝ) (eF eG : ℝ)
    (hf : ∀ x ≤ c, |f x - target x| ≤ eF)
    (hg : ∀ x ≥ c, |g x - target x| ≤ eG) (x : ℝ) :
    |glueAt c f g x - target x| ≤ max eF eG := by
  by_cases h : x ≤ c
  · simpa [glueAt, h] using (hf x h).trans (le_max_left eF eG)
  · simpa [glueAt, h] using (hg x (le_of_not_ge h)).trans (le_max_right eF eG)

#print axioms glueAt_continuous
#print axioms glueAt_abs_lipschitz
#print axioms glueAt_error

end StacksFrontier.FiniteCounting
