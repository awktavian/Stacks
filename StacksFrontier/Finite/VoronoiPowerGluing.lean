module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

variable {I D Z : Type*} [Fintype D]

noncomputable def powerValue (site : I → D → ℝ) (w : I → ℝ) (i : I) (x : D → ℝ) : ℝ :=
  (∑ d, (x d - site i d)^2) - w i

def powerCell (sites : Finset I) (site : I → D → ℝ) (w : I → ℝ) (i : I) :
    Set (D → ℝ) :=
  {x | ∀ j ∈ sites, powerValue site w i x ≤ powerValue site w j x}

theorem powerCell_cover (sites : Finset I) (hs : sites.Nonempty)
    (site : I → D → ℝ) (w : I → ℝ) (x : D → ℝ) :
    ∃ i ∈ sites, x ∈ powerCell sites site w i := by
  classical
  exact sites.exists_min_image (fun i => powerValue site w i x) hs

theorem powerCell_overlap_face (sites : Finset I) (site : I → D → ℝ) (w : I → ℝ)
    {i j : I} (hi : i ∈ sites) (hj : j ∈ sites) (x : D → ℝ) :
    x ∈ powerCell sites site w i ∩ powerCell sites site w j ↔
      x ∈ powerCell sites site w i ∧ powerValue site w i x = powerValue site w j x := by
  constructor
  · rintro ⟨hix, hjx⟩
    exact ⟨hix, le_antisymm (hix j hj) (hjx i hi)⟩
  · rintro ⟨hix, he⟩
    refine ⟨hix, ?_⟩
    intro k hk
    rw [← he]
    exact hix k hk

/-- The common quadratic term cancels, leaving an affine bisector equation. -/
theorem powerValue_difference (site : I → D → ℝ) (w : I → ℝ) (i j : I) (x : D → ℝ) :
    powerValue site w i x - powerValue site w j x =
      (∑ d, (2*x d*(site j d-site i d) + (site i d)^2 - (site j d)^2)) - w i + w j := by
  unfold powerValue
  have he : (∑ d, (x d - site i d)^2) - (∑ d, (x d - site j d)^2) =
      ∑ d, (2*x d*(site j d-site i d) + (site i d)^2 - (site j d)^2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  linarith

/-- Compatible local values glue uniquely on the finite closed-cell cover.
This is pointwise gluing; it does not postulate descent of arbitrary objects. -/
theorem powerCell_glue_unique (sites : Finset I) (hs : sites.Nonempty)
    (site : I → D → ℝ) (w : I → ℝ) (localValue : I → (D → ℝ) → Z)
    (compat : ∀ i ∈ sites, ∀ j ∈ sites, ∀ x ∈ powerCell sites site w i ∩
      powerCell sites site w j, localValue i x = localValue j x) :
    ∃! global : (D → ℝ) → Z, ∀ i ∈ sites, ∀ x ∈ powerCell sites site w i,
      global x = localValue i x := by
  classical
  let k := fun x => Classical.choose (powerCell_cover sites hs site w x)
  have hk : ∀ x, k x ∈ sites ∧ x ∈ powerCell sites site w (k x) :=
    fun x => Classical.choose_spec (powerCell_cover sites hs site w x)
  refine ⟨fun x => localValue (k x) x, ?_, ?_⟩
  · intro i hi x hx
    exact compat (k x) (hk x).1 i hi x ⟨(hk x).2,hx⟩
  · intro g hg
    funext x
    exact hg (k x) (hk x).1 x (hk x).2

theorem powerValue_continuous (site : I → D → ℝ) (w : I → ℝ) (i : I) :
    Continuous (powerValue site w i) := by
  unfold powerValue
  apply Continuous.sub _ continuous_const
  exact continuous_finsetSum _ fun d _ => ((continuous_apply d).sub continuous_const).pow 2

theorem powerCell_closed (sites : Finset I) (site : I → D → ℝ) (w : I → ℝ) (i : I) :
    IsClosed (powerCell sites site w i) := by
  have he : powerCell sites site w i =
      ⋂ j : sites, {x | powerValue site w i x ≤ powerValue site w j x} := by
    ext x
    simp [powerCell]
  rw [he]
  exact isClosed_iInter (fun j => isClosed_le (powerValue_continuous site w i)
    (powerValue_continuous site w j))

#print axioms powerCell_closed
#print axioms powerCell_cover
#print axioms powerCell_overlap_face
#print axioms powerValue_difference
#print axioms powerCell_glue_unique

end StacksFrontier.FiniteCounting
