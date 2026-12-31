module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Piecewise
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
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
    (hf : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L * |x - y|)
    (hg : ∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L * |x - y|) :
    ∀ x y, |glueAt c f g x - glueAt c f g y| ≤ L * |x - y| := by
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

/-!
## Two-sided exactness, seam-jump obstructions, and 1-torus periodic gluing

We sharpen the half-line seam gluing theorems above to exact equivalences with explicit
extremal witnesses, and lift the construction to periodic chart gluing on the 1-torus `ℝ / Tℤ`:
1. `glueAt_continuous_iff`: exact continuity equivalence `Continuous (glueAt c f g) ↔ f c = g c`.
2. Asymmetric Lipschitz gluing (`max L₁ L₂`) and joint two-parameter seam-jump Pareto optimality
   (`(∀ x y, |F x - F y| ≤ K * |x - y| + C) ↔ max L₁ L₂ ≤ K ∧ Δ ≤ C`) plus the impossibility of
   any global Lipschitz bound across a nonzero seam jump.
3. Exact error attainment (`glueAt_error_sharp`) by continuous seam-matching charts.
4. Periodic 1-torus gluing `gluePeriodic a T f`: exact continuity iff `f (a + T) = f a`,
   torus-quotient Lipschitz bound across all winding sheets `k : ℤ`, sharp factor-`1/2` torus
   oscillation diameter `L * (T / 2)`, and exact two-sided attainment by the symmetric tent wave.
-/

theorem glueAt_right_of_gt {c x : ℝ} {f g : ℝ → ℝ} (h : c < x) :
    glueAt c f g x = g x := by
  simp [glueAt, not_le.mpr h]

/-- **Exact two-sided continuity equivalence for half-line seam gluing:** given continuous
left/right charts on `Iic c` and `Ici c`, the glued map is continuous iff the charts agree
at the seam `c`. -/
theorem glueAt_continuous_iff (c : ℝ) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Iic c)) (hg : ContinuousOn g (Set.Ici c)) :
    Continuous (glueAt c f g) ↔ f c = g c := by
  constructor
  · intro hcont
    let u : ℕ → ℝ := fun n => c + 1 / ((n : ℝ) + 1)
    have hu_gt : ∀ n : ℕ, c < u n := fun n => by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds c) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using tendsto_const_nhds.add h0
    have hF : Filter.Tendsto (fun n => glueAt c f g (u n)) Filter.atTop (nhds (f c)) := by
      have h := (hcont.tendsto c).comp hu_tend
      simpa [Function.comp_def, glueAt_left le_rfl] using h
    have hG : Filter.Tendsto (fun n => glueAt c f g (u n)) Filter.atTop (nhds (g c)) := by
      have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin c (Set.Ici c)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Filter.Eventually.of_forall fun n => le_of_lt (hu_gt n))
      have hg_tend := (hg.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto.comp hu_within
      refine hg_tend.congr fun n => ?_
      exact (glueAt_right_of_gt (hu_gt n)).symm
    exact tendsto_nhds_unique hF hG
  · intro hs
    exact glueAt_continuous c f g hs hf hg

/-- Cross-seam convex-combination Lipschitz bound for asymmetric chart gains `L₁, L₂`. -/
theorem glueAt_cross_seam_bound (c L₁ L₂ : ℝ) (f g : ℝ → ℝ) (hs : f c = g c)
    (hf : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L₁ * |x - y|)
    (hg : ∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L₂ * |x - y|)
    {x y : ℝ} (hxc : x ≤ c) (hcy : c ≤ y) :
    |glueAt c f g x - glueAt c f g y| ≤ L₁ * (c - x) + L₂ * (y - c) := by
  rw [glueAt_left hxc, glueAt_right hcy hs]
  calc
    |f x - g y| = |(f x - f c) + (g c - g y)| := by rw [← hs]; congr 1; ring
    _ ≤ |f x - f c| + |g c - g y| := abs_add_le _ _
    _ ≤ L₁ * |x - c| + L₂ * |c - y| := add_le_add (hf x c hxc le_rfl) (hg c y le_rfl hcy)
    _ = L₁ * (c - x) + L₂ * (y - c) := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring

/-- Asymmetric half-line Lipschitz gluing: the global Lipschitz constant is `max L₁ L₂`. -/
theorem glueAt_abs_lipschitz_asymmetric (c L₁ L₂ : ℝ) (f g : ℝ → ℝ) (hs : f c = g c)
    (hf : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L₁ * |x - y|)
    (hg : ∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L₂ * |x - y|) :
    ∀ x y, |glueAt c f g x - glueAt c f g y| ≤ max L₁ L₂ * |x - y| := by
  refine glueAt_abs_lipschitz c (max L₁ L₂) f g hs ?_ ?_
  · intro x y hx hy
    exact (hf x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (abs_nonneg _))
  · intro x y hx hy
    exact (hg x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (abs_nonneg _))

/-- **Extremal witness for asymmetric Lipschitz gluing:** the piecewise linear hinge
`f x = L₁ * (x - c)`, `g x = L₂ * (x - c)` (`0 ≤ L₁, L₂`) pins the exact global Lipschitz
constant at `max L₁ L₂`. -/
theorem glueAt_abs_lipschitz_sharp (c L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    let f : ℝ → ℝ := fun x => L₁ * (x - c)
    let g : ℝ → ℝ := fun x => L₂ * (x - c)
    f c = g c ∧
      (∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L₁ * |x - y|) ∧
      (∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L₂ * |x - y|) ∧
      (∀ K : ℝ,
        (∀ x y, |glueAt c f g x - glueAt c f g y| ≤ K * |x - y|) ↔ max L₁ L₂ ≤ K) := by
  dsimp only
  have hs : L₁ * (c - c) = L₂ * (c - c) := by ring
  have hf : ∀ x y, x ≤ c → y ≤ c → |L₁ * (x - c) - L₁ * (y - c)| ≤ L₁ * |x - y| := by
    intro x y _ _
    have : L₁ * (x - c) - L₁ * (y - c) = L₁ * (x - y) := by ring
    rw [this, abs_mul, abs_of_nonneg hL₁]
  have hg : ∀ x y, c ≤ x → c ≤ y → |L₂ * (x - c) - L₂ * (y - c)| ≤ L₂ * |x - y| := by
    intro x y _ _
    have : L₂ * (x - c) - L₂ * (y - c) = L₂ * (x - y) := by ring
    rw [this, abs_mul, abs_of_nonneg hL₂]
  refine ⟨hs, hf, hg, fun K => ?_⟩
  constructor
  · intro hK
    have h1 := hK (c - 1) c
    rw [glueAt_left (by linarith), glueAt_left le_rfl] at h1
    have h1' : L₁ ≤ K := by
      have heq1 : L₁ * (c - 1 - c) - L₁ * (c - c) = -L₁ := by ring
      have heq2 : c - 1 - c = (-1 : ℝ) := by ring
      rw [heq1, heq2, abs_neg, abs_of_nonneg hL₁, abs_neg, abs_one, mul_one] at h1
      exact h1
    have h2 := hK c (c + 1)
    rw [glueAt_left le_rfl, glueAt_right_of_gt (by linarith : c < c + 1)] at h2
    have h2' : L₂ ≤ K := by
      have heq1 : L₁ * (c - c) - L₂ * (c + 1 - c) = -L₂ := by ring
      have heq2 : c - (c + 1) = (-1 : ℝ) := by ring
      rw [heq1, heq2, abs_neg, abs_of_nonneg hL₂, abs_neg, abs_one, mul_one] at h2
      exact h2
    exact max_le h1' h2'
  · intro hK x y
    exact (glueAt_abs_lipschitz_asymmetric c L₁ L₂ _ _ hs hf hg x y).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))

/-- **Seam-defect affine-plus-jump bound:** without requiring seam matching `f c = g c`,
Lipschitz half-line charts glue with global variation bounded by
`max L₁ L₂ * |x - y| + |g c - f c|`. -/
theorem glueAt_jump_bound (c L₁ L₂ : ℝ) (f g : ℝ → ℝ)
    (hf : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ L₁ * |x - y|)
    (hg : ∀ x y, c ≤ x → c ≤ y → |g x - g y| ≤ L₂ * |x - y|) :
    ∀ x y, |glueAt c f g x - glueAt c f g y| ≤ max L₁ L₂ * |x - y| + |g c - f c| := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (glueAt c f g x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  by_cases hy : y ≤ c
  · rw [glueAt_left (hxy.trans hy), glueAt_left hy]
    have h1 := (hf x y (hxy.trans hy) hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (abs_nonneg _))
    linarith [abs_nonneg (g c - f c)]
  by_cases hx : c < x
  · rw [glueAt_right_of_gt hx, glueAt_right_of_gt (lt_of_lt_of_le hx hxy)]
    have h2 := (hg x y (le_of_lt hx) (le_of_lt (lt_of_lt_of_le hx hxy))).trans
      (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (abs_nonneg _))
    linarith [abs_nonneg (g c - f c)]
  have hxc : x ≤ c := le_of_not_gt hx
  have hcy : c < y := lt_of_not_ge hy
  rw [glueAt_left hxc, glueAt_right_of_gt hcy]
  have htri : |f x - g y| ≤ |f x - f c| + |f c - g c| + |g c - g y| := by
    calc
      |f x - g y| = |(f x - f c) + (f c - g c) + (g c - g y)| := by congr 1; ring
      _ ≤ |(f x - f c) + (f c - g c)| + |g c - g y| := abs_add_le _ _
      _ ≤ |f x - f c| + |f c - g c| + |g c - g y| := by
        linarith [abs_add_le (f x - f c) (f c - g c)]
  have h1 : |f x - f c| ≤ max L₁ L₂ * (c - x) := by
    have h1' := (hf x c hxc le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (abs_nonneg _))
    have habs : |x - c| = c - x := by rw [abs_of_nonpos (by linarith), neg_sub]
    rwa [habs] at h1'
  have h2 : |g c - g y| ≤ max L₁ L₂ * (y - c) := by
    have h2' := (hg c y le_rfl (le_of_lt hcy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (abs_nonneg _))
    have habs : |c - y| = y - c := by rw [abs_of_nonpos (by linarith), neg_sub]
    rwa [habs] at h2'
  have hxy_abs : |x - y| = y - x := by
    rw [abs_of_nonpos (by linarith), neg_sub]
  rw [hxy_abs, abs_sub_comm (g c) (f c)]
  linarith

/-- **Joint two-parameter Pareto sharpness for seam-jump gluing:** for the jumped hinge
`f x = L₁ * (x - c)` and `g x = L₂ * (x - c) + Δ` (`0 ≤ L₁, L₂, Δ`), an affine bound
`K * |x - y| + C` holds for all `x, y` **if and only if** `max L₁ L₂ ≤ K ∧ Δ ≤ C`. -/
theorem glueAt_jump_sharp (c L₁ L₂ Δ : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hΔ : 0 ≤ Δ) :
    let f : ℝ → ℝ := fun x => L₁ * (x - c)
    let g : ℝ → ℝ := fun x => L₂ * (x - c) + Δ
    |g c - f c| = Δ ∧
      (∀ K C : ℝ,
        (∀ x y, |glueAt c f g x - glueAt c f g y| ≤ K * |x - y| + C) ↔
          max L₁ L₂ ≤ K ∧ Δ ≤ C) := by
  dsimp only
  have hjump : |L₂ * (c - c) + Δ - L₁ * (c - c)| = Δ := by
    have : L₂ * (c - c) + Δ - L₁ * (c - c) = Δ := by ring
    rw [this, abs_of_nonneg hΔ]
  have hf : ∀ x y, x ≤ c → y ≤ c → |L₁ * (x - c) - L₁ * (y - c)| ≤ L₁ * |x - y| := by
    intro x y _ _
    have : L₁ * (x - c) - L₁ * (y - c) = L₁ * (x - y) := by ring
    rw [this, abs_mul, abs_of_nonneg hL₁]
  have hg : ∀ x y, c ≤ x → c ≤ y →
      |(L₂ * (x - c) + Δ) - (L₂ * (y - c) + Δ)| ≤ L₂ * |x - y| := by
    intro x y _ _
    have : (L₂ * (x - c) + Δ) - (L₂ * (y - c) + Δ) = L₂ * (x - y) := by ring
    rw [this, abs_mul, abs_of_nonneg hL₂]
  refine ⟨hjump, fun K C => ?_⟩
  constructor
  · intro hKC
    have hC : Δ ≤ C := by
      by_contra hlt
      push Not at hlt
      have hden : (0 : ℝ) < |K| + 1 := by positivity
      let δ : ℝ := (Δ - C) / (|K| + 1)
      have hδ : 0 < δ := div_pos (by linarith) hden
      have hpair := hKC c (c + δ)
      rw [glueAt_left le_rfl, glueAt_right_of_gt (by linarith)] at hpair
      have hlhs : |L₁ * (c - c) - (L₂ * (c + δ - c) + Δ)| = L₂ * δ + Δ := by
        have h1 : L₁ * (c - c) - (L₂ * (c + δ - c) + Δ) = -(L₂ * δ + Δ) := by ring
        rw [h1, abs_neg, abs_of_nonneg (by nlinarith)]
      have hdist : |c - (c + δ)| = δ := by
        have : c - (c + δ) = -δ := by ring
        rw [this, abs_neg, abs_of_pos hδ]
      rw [hlhs, hdist] at hpair
      have hKδ : K * δ ≤ |K| * δ := mul_le_mul_of_nonneg_right (le_abs_self K) (le_of_lt hδ)
      have hKδ_lt : |K| * δ < Δ - C := by
        have hmul : (|K| + 1) * δ = Δ - C := mul_div_cancel₀ _ (ne_of_gt hden)
        nlinarith
      nlinarith
    have hK₁ : L₁ ≤ K := by
      by_contra hlt
      push Not at hlt
      let R : ℝ := (|C| + 1) / (L₁ - K)
      have hR : 0 < R := div_pos (by positivity) (by linarith)
      have hpair := hKC (c - R) c
      rw [glueAt_left (by linarith), glueAt_left le_rfl] at hpair
      have hlhs : |L₁ * (c - R - c) - L₁ * (c - c)| = L₁ * R := by
        have : L₁ * (c - R - c) - L₁ * (c - c) = -(L₁ * R) := by ring
        rw [this, abs_neg, abs_of_nonneg (mul_nonneg hL₁ (le_of_lt hR))]
      have hdist : |c - R - c| = R := by
        have : c - R - c = -R := by ring
        rw [this, abs_neg, abs_of_pos hR]
      rw [hlhs, hdist] at hpair
      have hmul : (L₁ - K) * R = |C| + 1 := mul_div_cancel₀ _ (by linarith)
      have hC_le : C ≤ |C| := le_abs_self C
      linarith
    have hK₂ : L₂ ≤ K := by
      by_contra hlt
      push Not at hlt
      let R : ℝ := (|C| + 1) / (L₂ - K)
      have hR : 0 < R := div_pos (by positivity) (by linarith)
      have hpair := hKC (c + 1) (c + 1 + R)
      rw [glueAt_right_of_gt (by linarith), glueAt_right_of_gt (by linarith)] at hpair
      have hlhs : |(L₂ * (c + 1 - c) + Δ) - (L₂ * (c + 1 + R - c) + Δ)| = L₂ * R := by
        have : (L₂ * (c + 1 - c) + Δ) - (L₂ * (c + 1 + R - c) + Δ) = -(L₂ * R) := by ring
        rw [this, abs_neg, abs_of_nonneg (mul_nonneg hL₂ (le_of_lt hR))]
      have hdist : |(c + 1) - (c + 1 + R)| = R := by
        have : (c + 1) - (c + 1 + R) = -R := by ring
        rw [this, abs_neg, abs_of_pos hR]
      rw [hlhs, hdist] at hpair
      have hmul : (L₂ - K) * R = |C| + 1 := mul_div_cancel₀ _ (by linarith)
      have hC_le : C ≤ |C| := le_abs_self C
      linarith
    exact ⟨max_le hK₁ hK₂, hC⟩
  · rintro ⟨hK, hC⟩ x y
    have hbd := glueAt_jump_bound c L₁ L₂ _ _ hf hg x y
    rw [hjump] at hbd
    have hmul : max L₁ L₂ * |x - y| ≤ K * |x - y| :=
      mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    linarith

/-- **Lipschitz obstruction from seam mismatch:** if the right chart `g` is continuous on `Ici c`
and `f c ≠ g c`, then `glueAt c f g` admits no global Lipschitz constant `K`. -/
theorem glueAt_not_lipschitz_of_seam_ne (c : ℝ) (f g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici c)) (hne : f c ≠ g c) :
    ¬ ∃ K : ℝ, ∀ x y, |glueAt c f g x - glueAt c f g y| ≤ K * |x - y| := by
  rintro ⟨K, hK⟩
  let u : ℕ → ℝ := fun n => c + 1 / ((n : ℝ) + 1)
  have hu_gt : ∀ n : ℕ, c < u n := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds c) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.add h0
  have hG : Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds (g c)) := by
    have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin c (Set.Ici c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Filter.Eventually.of_forall fun n => le_of_lt (hu_gt n))
    exact (hg.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto.comp hu_within
  have hF : Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds (f c)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK_tend : Filter.Tendsto (fun n : ℕ => |K| * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hmul := (tendsto_const_nhds (x := |K|)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [mul_zero] at hmul
    rw [Metric.tendsto_atTop] at hK_tend
    obtain ⟨N, hN⟩ := hK_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hdist_u : |u n - c| = 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have heq : u n - c = 1 / ((n : ℝ) + 1) := by simp [u]
      rw [heq, abs_of_pos hpos]
    have hbound := hK (u n) c
    rw [glueAt_right_of_gt (hu_gt n), glueAt_left le_rfl, hdist_u] at hbound
    have hle : K * (1 / ((n : ℝ) + 1)) ≤ |K| * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [Real.dist_eq]
    linarith
  exact hne (tendsto_nhds_unique hF hG)

/-- **Sharp error attainment for `glueAt_error`:** for any `0 ≤ eF, eG`, there exist globally
continuous seam-matching charts `f, g` approximating `target = 0` within `eF` on `Iic c` and
`eG` on `Ici c` whose exact global error is `max eF eG`. -/
theorem glueAt_error_sharp (c eF eG : ℝ) (heF : 0 ≤ eF) (heG : 0 ≤ eG) :
    let f : ℝ → ℝ := fun x => min eF (eF * (c - x))
    let g : ℝ → ℝ := fun x => min eG (eG * (x - c))
    f c = g c ∧
      Continuous (glueAt c f g) ∧
      (∀ x ≤ c, |f x - 0| ≤ eF) ∧
      (∀ x ≥ c, |g x - 0| ≤ eG) ∧
      (∀ E : ℝ, (∀ x, |glueAt c f g x - 0| ≤ E) ↔ max eF eG ≤ E) := by
  dsimp only
  have hs : min eF (eF * (c - c)) = min eG (eG * (c - c)) := by
    simp [min_eq_right heF, min_eq_right heG]
  have hf_cont : Continuous (fun x => min eF (eF * (c - x))) :=
    continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))
  have hg_cont : Continuous (fun x => min eG (eG * (x - c))) :=
    continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const))
  have hcont : Continuous (glueAt c (fun x => min eF (eF * (c - x)))
      (fun x => min eG (eG * (x - c)))) :=
    glueAt_continuous c _ _ hs hf_cont.continuousOn hg_cont.continuousOn
  have hf_err : ∀ x ≤ c, |min eF (eF * (c - x)) - 0| ≤ eF := by
    intro x hx
    rw [sub_zero, abs_of_nonneg (le_min heF (mul_nonneg heF (by linarith)))]
    exact min_le_left _ _
  have hg_err : ∀ x ≥ c, |min eG (eG * (x - c)) - 0| ≤ eG := by
    intro x hx
    rw [sub_zero, abs_of_nonneg (le_min heG (mul_nonneg heG (by linarith)))]
    exact min_le_left _ _
  refine ⟨hs, hcont, hf_err, hg_err, fun E => ?_⟩
  constructor
  · intro hE
    have h1 := hE (c - 1)
    rw [glueAt_left (by linarith)] at h1
    have h1' : eF ≤ E := by
      have : min eF (eF * (c - (c - 1))) = eF := by
        have hmul : eF * (c - (c - 1)) = eF := by ring
        rw [hmul, min_self]
      rw [this, sub_zero, abs_of_nonneg heF] at h1
      exact h1
    have h2 := hE (c + 1)
    rw [glueAt_right (by linarith) hs] at h2
    have h2' : eG ≤ E := by
      have : min eG (eG * (c + 1 - c)) = eG := by
        have hmul : eG * (c + 1 - c) = eG := by ring
        rw [hmul, min_self]
      rw [this, sub_zero, abs_of_nonneg heG] at h2
      exact h2
    exact max_le h1' h2'
  · intro hE x
    exact (glueAt_error c _ _ (fun _ => 0) eF eG hf_err hg_err x).trans hE

/-!
## Periodic 1-torus chart gluing (`ℝ / Tℤ`) and sharp factor-1/2 oscillation diameter
-/

/-- Periodic extension of a fundamental-domain chart `f` on `[a, a + T)` to `ℝ / Tℤ`. -/
noncomputable def gluePeriodic (a T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (a + Int.fract ((x - a) / T) * T)

theorem gluePeriodic_periodic (a T : ℝ) (hT : T ≠ 0) (f : ℝ → ℝ) :
    Function.Periodic (gluePeriodic a T f) T := by
  intro x
  unfold gluePeriodic
  have hshift : (x + T - a) / T = (x - a) / T + 1 := by
    field_simp [hT]
    ring
  rw [hshift, Int.fract_add_one]

theorem gluePeriodic_add_int_mul (a T : ℝ) (hT : T ≠ 0) (f : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    gluePeriodic a T f (x + (k : ℝ) * T) = gluePeriodic a T f x := by
  unfold gluePeriodic
  have hshift : (x + (k : ℝ) * T - a) / T = (x - a) / T + (k : ℝ) := by
    field_simp [hT]
    ring
  rw [hshift, Int.fract_add_intCast]

theorem gluePeriodic_eq_on_Ico {a T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ico a (a + T)) :
    gluePeriodic a T f x = f x := by
  unfold gluePeriodic
  have h0 : 0 ≤ (x - a) / T := div_nonneg (by linarith [hx.1]) (le_of_lt hT)
  have h1 : (x - a) / T < 1 := (div_lt_one hT).mpr (by linarith [hx.2])
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, div_mul_cancel₀ _ (ne_of_gt hT)]
  ring_nf

theorem gluePeriodic_at_right {a T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    gluePeriodic a T f (a + T) = f a := by
  unfold gluePeriodic
  have h1 : (a + T - a) / T = 1 := by field_simp [ne_of_gt hT]; ring
  rw [h1, Int.fract_one, zero_mul, add_zero]

theorem gluePeriodic_eq_on_Icc {a T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hs : f (a + T) = f a) {x : ℝ} (hx : x ∈ Set.Icc a (a + T)) :
    gluePeriodic a T f x = f x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [gluePeriodic_at_right hT f, hs]
  · exact gluePeriodic_eq_on_Ico hT f ⟨hx.1, hlt⟩

/-- **Exact two-sided continuity equivalence on the 1-torus `ℝ / Tℤ`:** for a chart `f`
continuous on the closed fundamental domain `[a, a + T]`, its periodic extension is globally
continuous **if and only if** the boundary seam closes (`f (a + T) = f a`). -/
theorem gluePeriodic_continuous_iff {a T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a (a + T))) :
    Continuous (gluePeriodic a T f) ↔ f (a + T) = f a := by
  constructor
  · intro hcont
    let u : ℕ → ℝ := fun n => a + T - T / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ico a (a + T) := fun n => by
      have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < T / ((n : ℝ) + 2) := by positivity
      have hle : T / ((n : ℝ) + 2) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds (a + T)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have h2 : Filter.Tendsto (fun n : ℕ => T / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hmul := tendsto_const_nhds (x := T).mul h1
        rw [mul_zero] at hmul
        refine hmul.congr fun n => ?_
        push_cast
        ring
      simpa [u] using tendsto_const_nhds.sub h2
    have hF : Filter.Tendsto (fun n => gluePeriodic a T f (u n)) Filter.atTop (nhds (f a)) := by
      have h := (hcont.tendsto (a + T)).comp hu_tend
      simpa [Function.comp_def, gluePeriodic_at_right hT f] using h
    have hG : Filter.Tendsto (fun n => gluePeriodic a T f (u n))
        Filter.atTop (nhds (f (a + T))) := by
      have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin (a + T) (Set.Icc a (a + T))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Filter.Eventually.of_forall fun n => ⟨(hu_mem n).1, le_of_lt (hu_mem n).2⟩)
      have hf_tend := (hf.continuousWithinAt ⟨by linarith, le_rfl⟩).tendsto.comp hu_within
      refine hf_tend.congr fun n => ?_
      exact (gluePeriodic_eq_on_Ico hT f (hu_mem n)).symm
    exact tendsto_nhds_unique hG hF
  · intro hs
    have hcont_at_base : ∀ y ∈ Set.Ico a (a + T), ContinuousAt (gluePeriodic a T f) y := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hgt
      · have hleft : ContinuousOn (gluePeriodic a T f) (Set.Icc (a - T) a) := by
          have hshift_cont : ContinuousOn (fun z => f (z + T)) (Set.Icc (a - T) a) := by
            refine hf.comp (continuous_id.add continuous_const).continuousOn ?_
            intro z hz
            exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
          refine hshift_cont.congr fun z hz => ?_
          have hz_mem : z + T ∈ Set.Icc a (a + T) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
          rw [← gluePeriodic_periodic a T (ne_of_gt hT) f z, gluePeriodic_eq_on_Icc hT hs hz_mem]
        have hright : ContinuousOn (gluePeriodic a T f) (Set.Icc a (a + T)) :=
          hf.congr fun z hz => gluePeriodic_eq_on_Icc hT hs hz
        have hunion : Set.Icc (a - T) a ∪ Set.Icc a (a + T) = Set.Icc (a - T) (a + T) :=
          Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
        have hbig : ContinuousOn (gluePeriodic a T f) (Set.Icc (a - T) (a + T)) := by
          rw [← hunion]
          exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
        exact hbig.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      · have hopen : ContinuousOn (gluePeriodic a T f) (Set.Ioo a (a + T)) :=
          (hf.mono Set.Ioo_subset_Icc_self).congr fun z hz =>
            gluePeriodic_eq_on_Ico hT f ⟨le_of_lt hz.1, hz.2⟩
        exact hopen.continuousAt (Ioo_mem_nhds hgt hy.2)
    rw [continuous_iff_continuousAt]
    intro x
    let k : ℤ := ⌊(x - a) / T⌋
    let y : ℝ := x - (k : ℝ) * T
    have hy_mem : y ∈ Set.Ico a (a + T) := by
      have hfl : (k : ℝ) ≤ (x - a) / T := Int.floor_le _
      have hlt : (x - a) / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (k : ℝ) * T ≤ x - a := (le_div_iff₀ hT).mp hfl
      have h2 : x - a < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
      exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hcont_y := hcont_at_base y hy_mem
    have hsub : ContinuousAt (fun z : ℝ => z - (k : ℝ) * T) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hcomp : ContinuousAt (fun z => gluePeriodic a T f (z - (k : ℝ) * T)) x :=
      ContinuousAt.comp (g := gluePeriodic a T f) (f := fun z => z - (k : ℝ) * T) hcont_y hsub
    refine hcomp.congr ?_
    filter_upwards with z
    have hshift : z = (z - (k : ℝ) * T) + (k : ℝ) * T := by ring
    conv_rhs => rw [hshift]
    exact (gluePeriodic_add_int_mul a T (ne_of_gt hT) f (z - (k : ℝ) * T) k).symm

/-- Global Lipschitz gluing of a seam-matching chart `f` on `[a, a + T]` to all of `ℝ`. -/
theorem gluePeriodic_abs_lipschitz {a T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hs : f (a + T) = f a)
    (hf : ∀ x ∈ Set.Icc a (a + T), ∀ y ∈ Set.Icc a (a + T), |f x - f y| ≤ L * |x - y|) :
    ∀ x y, |gluePeriodic a T f x - gluePeriodic a T f y| ≤ L * |x - y| := by
  have hordered : ∀ (n : ℕ) (x y : ℝ), x ≤ y →
      ⌊(y - a) / T⌋ - ⌊(x - a) / T⌋ = (n : ℤ) →
      |gluePeriodic a T f x - gluePeriodic a T f y| ≤ L * (y - x) := by
    intro n
    induction n with
    | zero =>
      intro x y hxy hdiff
      have hkeq : ⌊(y - a) / T⌋ = ⌊(x - a) / T⌋ := sub_eq_zero.mp hdiff
      let k : ℤ := ⌊(x - a) / T⌋
      let x' : ℝ := x - (k : ℝ) * T
      let y' : ℝ := y - (k : ℝ) * T
      have hx_mem : x' ∈ Set.Icc a (a + T) := by
        have h1 : (k : ℝ) * T ≤ x - a := (le_div_iff₀ hT).mp (Int.floor_le _)
        have h2 : x - a < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
        exact ⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩
      have hy_mem : y' ∈ Set.Icc a (a + T) := by
        have hfl_y : (k : ℝ) ≤ (y - a) / T := by
          change ((⌊(x - a) / T⌋ : ℤ) : ℝ) ≤ (y - a) / T
          rw [← hkeq]
          exact Int.floor_le _
        have hlt_y : (y - a) / T < (k : ℝ) + 1 := by
          change (y - a) / T < ((⌊(x - a) / T⌋ : ℤ) : ℝ) + 1
          rw [← hkeq]
          exact Int.lt_floor_add_one _
        have h1 : (k : ℝ) * T ≤ y - a := (le_div_iff₀ hT).mp hfl_y
        have h2 : y - a < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt_y
        exact ⟨by dsimp [y']; linarith, by dsimp [y']; linarith⟩
      have hFx : gluePeriodic a T f x = f x' := by
        have hsh : x = x' + (k : ℝ) * T := by dsimp [x']; ring
        rw [hsh, gluePeriodic_add_int_mul a T (ne_of_gt hT) f x' k,
          gluePeriodic_eq_on_Icc hT hs hx_mem]
      have hFy : gluePeriodic a T f y = f y' := by
        have hsh : y = y' + (k : ℝ) * T := by dsimp [y']; ring
        rw [hsh, gluePeriodic_add_int_mul a T (ne_of_gt hT) f y' k,
          gluePeriodic_eq_on_Icc hT hs hy_mem]
      rw [hFx, hFy]
      have hdist : |x' - y'| = y - x := by
        have : x' - y' = -(y - x) := by dsimp [x', y']; ring
        rw [this, abs_neg, abs_of_nonneg (by linarith)]
      simpa [hdist] using hf x' hx_mem y' hy_mem
    | succ n ih =>
      intro x y hxy hdiff
      let k : ℤ := ⌊(x - a) / T⌋
      let m : ℝ := a + ((k + 1 : ℤ) : ℝ) * T
      have hxm : x ≤ m := by
        have h2 : x - a < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
        dsimp [m]
        push_cast
        linarith
      have hmy : m ≤ y := by
        have hk1 : k + 1 ≤ ⌊(y - a) / T⌋ := by omega
        have hfl : ((k + 1 : ℤ) : ℝ) ≤ (y - a) / T :=
          le_trans (by exact_mod_cast hk1) (Int.floor_le _)
        have hmul : ((k + 1 : ℤ) : ℝ) * T ≤ y - a := (le_div_iff₀ hT).mp hfl
        dsimp [m]
        linarith
      have hm_floor : ⌊(m - a) / T⌋ = k + 1 := by
        have heq : (m - a) / T = ((k + 1 : ℤ) : ℝ) := by
          dsimp [m]
          field_simp [ne_of_gt hT]
          ring
        rw [heq, Int.floor_intCast]
      have hstep : |gluePeriodic a T f x - gluePeriodic a T f m| ≤ L * (m - x) := by
        let x' : ℝ := x - (k : ℝ) * T
        have hx_mem : x' ∈ Set.Icc a (a + T) := by
          have h1 : (k : ℝ) * T ≤ x - a := (le_div_iff₀ hT).mp (Int.floor_le _)
          have h2 : x - a < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
          exact ⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩
        have hFx : gluePeriodic a T f x = f x' := by
          have hsh : x = x' + (k : ℝ) * T := by dsimp [x']; ring
          rw [hsh, gluePeriodic_add_int_mul a T (ne_of_gt hT) f x' k,
            gluePeriodic_eq_on_Icc hT hs hx_mem]
        have hFm : gluePeriodic a T f m = f (a + T) := by
          have hsh : m = a + ((k + 1 : ℤ) : ℝ) * T := rfl
          rw [hsh, gluePeriodic_add_int_mul a T (ne_of_gt hT) f a (k + 1),
            gluePeriodic_eq_on_Ico hT f ⟨le_rfl, by linarith⟩, hs]
        rw [hFx, hFm]
        have hdist : |x' - (a + T)| = m - x := by
          have : x' - (a + T) = -(m - x) := by dsimp [x', m]; push_cast; ring
          rw [this, abs_neg, abs_of_nonneg (by linarith)]
        simpa [hdist] using hf x' hx_mem (a + T) ⟨by linarith, le_rfl⟩
      have hrest := ih m y hmy (by omega)
      calc
        |gluePeriodic a T f x - gluePeriodic a T f y|
            = |(gluePeriodic a T f x - gluePeriodic a T f m) +
                (gluePeriodic a T f m - gluePeriodic a T f y)| := by congr 1; ring
        _ ≤ |gluePeriodic a T f x - gluePeriodic a T f m| +
              |gluePeriodic a T f m - gluePeriodic a T f y| := abs_add_le _ _
        _ ≤ L * (m - x) + L * (y - m) := add_le_add hstep hrest
        _ = L * (y - x) := by ring
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (gluePeriodic a T f x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  have hfl_le : ⌊(x - a) / T⌋ ≤ ⌊(y - a) / T⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hT))
  have hdiff_nonneg : 0 ≤ ⌊(y - a) / T⌋ - ⌊(x - a) / T⌋ := sub_nonneg.mpr hfl_le
  set n : ℕ := (⌊(y - a) / T⌋ - ⌊(x - a) / T⌋).toNat
  have hn : ⌊(y - a) / T⌋ - ⌊(x - a) / T⌋ = (n : ℤ) :=
    (Int.toNat_of_nonneg hdiff_nonneg).symm
  have hbd := hordered n x y hxy hn
  have hdist : |x - y| = y - x := by rw [abs_of_nonpos (by linarith), neg_sub]
  rwa [hdist]

/-- **Torus-quotient Lipschitz bound on `ℝ / Tℤ`:** a seam-matching `L`-Lipschitz chart on
`[a, a + T]` respects the quotient metric across every integer winding shift `k : ℤ`. -/
theorem gluePeriodic_torus_lipschitz {a T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hs : f (a + T) = f a)
    (hf : ∀ x ∈ Set.Icc a (a + T), ∀ y ∈ Set.Icc a (a + T), |f x - f y| ≤ L * |x - y|)
    (x y : ℝ) (k : ℤ) :
    |gluePeriodic a T f x - gluePeriodic a T f y| ≤ L * |x - (y + (k : ℝ) * T)| := by
  rw [← gluePeriodic_add_int_mul a T (ne_of_gt hT) f y k]
  exact gluePeriodic_abs_lipschitz hT hs hf x (y + (k : ℝ) * T)

/-- **Sharp factor-1/2 torus oscillation bound:** any seam-matching `L`-Lipschitz chart on
`[a, a + T]` has global oscillation at most `L * (T / 2)` (half the naive interval diameter
`L * T`, because the torus distance on `ℝ / Tℤ` is bounded by `T / 2`). -/
theorem gluePeriodic_oscillation_bound {a T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hs : f (a + T) = f a)
    (hf : ∀ x ∈ Set.Icc a (a + T), ∀ y ∈ Set.Icc a (a + T), |f x - f y| ≤ L * |x - y|)
    (x y : ℝ) :
    |gluePeriodic a T f x - gluePeriodic a T f y| ≤ L * (T / 2) := by
  let u : ℝ := (x - y) / T
  let k₀ : ℤ := ⌊u⌋
  have hfr_nonneg : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hfr_lt : Int.fract u < 1 := Int.fract_lt_one u
  by_cases hhalf : Int.fract u ≤ 1 / 2
  · have hdist : |x - (y + (k₀ : ℝ) * T)| ≤ T / 2 := by
      have heq : x - (y + (k₀ : ℝ) * T) = Int.fract u * T := by
        have h1 : Int.fract u = (x - y) / T - (k₀ : ℝ) := rfl
        rw [h1]
        field_simp [ne_of_gt hT]
        ring
      rw [heq, abs_of_nonneg (mul_nonneg hfr_nonneg (le_of_lt hT))]
      nlinarith
    exact (gluePeriodic_torus_lipschitz hT hs hf x y k₀).trans
      (mul_le_mul_of_nonneg_left hdist hL)
  · have hdist : |x - (y + ((k₀ + 1 : ℤ) : ℝ) * T)| ≤ T / 2 := by
      have heq : x - (y + ((k₀ + 1 : ℤ) : ℝ) * T) = (Int.fract u - 1) * T := by
        have h1 : Int.fract u = (x - y) / T - (k₀ : ℝ) := rfl
        rw [h1]
        push_cast
        field_simp [ne_of_gt hT]
        ring
      rw [heq, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hT))]
      nlinarith
    exact (gluePeriodic_torus_lipschitz hT hs hf x y (k₀ + 1)).trans
      (mul_le_mul_of_nonneg_left hdist hL)

/-- Symmetric tent chart on `[a, a + T]` of slope `L`, vanishing at `a` and `a + T` and peaking
at `L * (T / 2)` at the midpoint `a + T / 2`. -/
noncomputable def tentChart (a T L : ℝ) (x : ℝ) : ℝ :=
  L * (T / 2 - |x - (a + T / 2)|)

/-- **Joint extremal witness for 1-torus gluing:** the periodic tent wave
`gluePeriodic a T (tentChart a T L)` (`0 < T`, `0 ≤ L`) is globally continuous, attains exact
oscillation `L * (T / 2)` between `a` and `a + T / 2`, and simultaneously pins both:
1. the global oscillation diameter at `L * (T / 2)`, and
2. the torus-quotient Lipschitz constant at `L`. -/
theorem tentChart_sharp {a T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) :
    tentChart a T L (a + T) = tentChart a T L a ∧
      Continuous (gluePeriodic a T (tentChart a T L)) ∧
      |gluePeriodic a T (tentChart a T L) (a + T / 2) -
          gluePeriodic a T (tentChart a T L) a| = L * (T / 2) ∧
      (∀ D : ℝ,
        (∀ x y, |gluePeriodic a T (tentChart a T L) x -
            gluePeriodic a T (tentChart a T L) y| ≤ D) ↔ L * (T / 2) ≤ D) ∧
      (∀ K : ℝ,
        (∀ x y, ∀ k : ℤ,
          |gluePeriodic a T (tentChart a T L) x -
              gluePeriodic a T (tentChart a T L) y| ≤ K * |x - (y + (k : ℝ) * T)|) ↔ L ≤ K) := by
  have hs : tentChart a T L (a + T) = tentChart a T L a := by
    unfold tentChart
    have h1 : a + T - (a + T / 2) = T / 2 := by ring
    have h2 : a - (a + T / 2) = -(T / 2) := by ring
    rw [h1, h2, abs_neg]
  have hcont_tent : Continuous (tentChart a T L) :=
    continuous_const.mul
      (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hcont : Continuous (gluePeriodic a T (tentChart a T L)) :=
    (gluePeriodic_continuous_iff hT (tentChart a T L) hcont_tent.continuousOn).mpr hs
  have hlip : ∀ x ∈ Set.Icc a (a + T), ∀ y ∈ Set.Icc a (a + T),
      |tentChart a T L x - tentChart a T L y| ≤ L * |x - y| := by
    intro x _ y _
    unfold tentChart
    have heq : L * (T / 2 - |x - (a + T / 2)|) - L * (T / 2 - |y - (a + T / 2)|) =
        L * (|y - (a + T / 2)| - |x - (a + T / 2)|) := by ring
    rw [heq, abs_mul, abs_of_nonneg hL]
    have hrev : abs (|y - (a + T / 2)| - |x - (a + T / 2)|) ≤ |x - y| := by
      calc
        abs (|y - (a + T / 2)| - |x - (a + T / 2)|)
            ≤ |(y - (a + T / 2)) - (x - (a + T / 2))| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |x - y| := by
          have : (y - (a + T / 2)) - (x - (a + T / 2)) = -(x - y) := by ring
          rw [this, abs_neg]
    exact mul_le_mul_of_nonneg_left hrev hL
  have hpeak :
      |gluePeriodic a T (tentChart a T L) (a + T / 2) -
          gluePeriodic a T (tentChart a T L) a| = L * (T / 2) := by
    rw [gluePeriodic_eq_on_Ico hT _ ⟨by linarith, by linarith⟩,
      gluePeriodic_eq_on_Ico hT _ ⟨le_rfl, by linarith⟩]
    unfold tentChart
    have h1 : a + T / 2 - (a + T / 2) = 0 := by ring
    have h2 : a - (a + T / 2) = -(T / 2) := by ring
    have hhalf_pos : 0 < T / 2 := by linarith
    rw [h1, abs_zero, sub_zero, h2, abs_neg, abs_of_pos hhalf_pos, sub_self, mul_zero,
      sub_zero, abs_of_nonneg (mul_nonneg hL (le_of_lt hhalf_pos))]
  refine ⟨hs, hcont, hpeak, ?_, ?_⟩
  · intro D
    constructor
    · intro hD
      have h := hD (a + T / 2) a
      rwa [hpeak] at h
    · intro hD x y
      exact (gluePeriodic_oscillation_bound hT hL hs hlip x y).trans hD
  · intro K
    constructor
    · intro hK
      have h := hK (a + T / 2) a 0
      rw [hpeak, Int.cast_zero, zero_mul, add_zero] at h
      have hdist : |a + T / 2 - a| = T / 2 := by
        have : a + T / 2 - a = T / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
      rw [hdist] at h
      exact le_of_mul_le_mul_right h (by linarith)
    · intro hK x y k
      exact (gluePeriodic_torus_lipschitz hT hs hlip x y k).trans
        (mul_le_mul_of_nonneg_right hK (abs_nonneg _))

#print axioms glueAt_continuous
#print axioms glueAt_abs_lipschitz
#print axioms glueAt_error
#print axioms glueAt_continuous_iff
#print axioms glueAt_cross_seam_bound
#print axioms glueAt_abs_lipschitz_asymmetric
#print axioms glueAt_abs_lipschitz_sharp
#print axioms glueAt_jump_bound
#print axioms glueAt_jump_sharp
#print axioms glueAt_not_lipschitz_of_seam_ne
#print axioms glueAt_error_sharp
#print axioms gluePeriodic_periodic
#print axioms gluePeriodic_continuous_iff
#print axioms gluePeriodic_abs_lipschitz
#print axioms gluePeriodic_torus_lipschitz
#print axioms gluePeriodic_oscillation_bound
#print axioms tentChart_sharp

end StacksFrontier.FiniteCounting
