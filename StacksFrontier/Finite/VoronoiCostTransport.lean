module

public import StacksFrontier.Finite.VoronoiPowerGluing
import all StacksFrontier.Finite.VoronoiPowerGluing
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Power cells under a transported chart and under metric reset
Changing coordinates preserves every comparison if the power cost is pushed
through the inverse chart. Refitting an untransported Euclidean metric is a
different model and can remove ties or reverse strict nearest-site assignments. -/
public section

namespace StacksFrontier.Finite.VoronoiCostTransport

open StacksFrontier.FiniteCounting

variable {I D X : Type*} [Fintype D]

/-- The power cost represented in the new coordinates, with old site weights. -/
noncomputable def chartCost (chart : (D → ℝ) ≃ X) (site : I → D → ℝ)
    (weight : I → ℝ) (i : I) (y : X) : ℝ :=
  powerValue site weight i (chart.symm y)

/-- Even on boundaries, the image cell is exactly the cell of transported costs. -/
theorem chart_cell_iff (chart : (D → ℝ) ≃ X) (sites : Finset I)
    (site : I → D → ℝ) (weight : I → ℝ) (i : I) (y : X) :
    y ∈ chart '' powerCell sites site weight i ↔
      ∀ j ∈ sites, chartCost chart site weight i y ≤ chartCost chart site weight j y := by
  constructor
  · rintro ⟨x,hx,rfl⟩ j hj
    simpa [chartCost] using hx j hj
  · intro hy
    exact ⟨chart.symm y,hy,chart.apply_symm_apply y⟩

theorem chart_tie_iff (chart : (D → ℝ) ≃ X) (site : I → D → ℝ)
    (weight : I → ℝ) (i j : I) (x : D → ℝ) :
    chartCost chart site weight i (chart x) = chartCost chart site weight j (chart x) ↔
      powerValue site weight i x = powerValue site weight j x := by
  simp [chartCost]

/-- Pulling back the native cost after componentwise rescaling divides each
transformed coordinate difference by its actual scale before squaring. -/
theorem diagonal_transport_formula (a : D → ℝ) (ha : ∀ d, a d ≠ 0)
    (site : I → D → ℝ) (weight : I → ℝ) (i : I) (x : D → ℝ) :
    (∑ d, ((a d*x d - a d*site i d) / a d)^2) - weight i =
      powerValue site weight i x := by
  unfold powerValue
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  field_simp [ha d]

/-- A simple invertible rational stretch fixing the origin. -/
noncomputable def stretchFirst : (Fin 2 → ℝ) ≃ (Fin 2 → ℝ) where
  toFun x := ![2*x 0,x 1]
  invFun y := ![y 0/2,y 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by
    funext i
    fin_cases i
    · simp; ring
    · simp

def sitesAt (h : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  if i = 0 then ![1,0] else ![0,h]

/-- Resetting the metric after stretching removes a genuine power-cell seam. -/
theorem reset_removes_tie :
    let sites : Finset (Fin 2) := Finset.univ
    let site := sitesAt 1
    let weight : Fin 2 → ℝ := fun _ => 0
    (0 : Fin 2 → ℝ) ∈ powerCell sites site weight 0 ∧
    (0 : Fin 2 → ℝ) ∈ powerCell sites site weight 1 ∧
    (0 : Fin 2 → ℝ) ∉ powerCell sites (stretchFirst ∘ site) weight 0 ∧
    (0 : Fin 2 → ℝ) ∈ powerCell sites (stretchFirst ∘ site) weight 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    fin_cases j <;> norm_num [powerValue, sitesAt, Fin.sum_univ_two]
  · intro j _
    fin_cases j <;> norm_num [powerValue, sitesAt, Fin.sum_univ_two]
  · intro h
    have hh := h 1 (Finset.mem_univ 1)
    norm_num [powerValue, sitesAt, stretchFirst, Fin.sum_univ_two] at hh
  · intro j _
    fin_cases j <;> norm_num [powerValue, sitesAt, stretchFirst, Fin.sum_univ_two]

/-- Even away from a seam, recomputing Euclidean distances can flip the owner. -/
theorem reset_reverses_strict_owner :
    let site := sitesAt (3/2)
    let weight : Fin 2 → ℝ := fun _ => 0
    powerValue site weight 0 0 < powerValue site weight 1 0 ∧
      powerValue (stretchFirst ∘ site) weight 1 0 <
        powerValue (stretchFirst ∘ site) weight 0 0 := by
  norm_num [powerValue, sitesAt, stretchFirst, Fin.sum_univ_two]

end StacksFrontier.Finite.VoronoiCostTransport
