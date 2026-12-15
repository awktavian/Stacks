module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

public section
namespace StacksFrontier.FiniteCounting

/-- Changing the order of two continuous trajectories on a line forces coincidence. -/
theorem crossing_forces_collision {a b : ℝ} (hab : a ≤ b) (x y : ℝ → ℝ)
    (hx : ContinuousOn x (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (ha : x a ≤ y a) (hb : y b ≤ x b) :
    ∃ t ∈ Set.Icc a b, x t = y t := by
  have hz : (0 : ℝ) ∈ Set.Icc ((x - y) a) ((x - y) b) :=
    ⟨sub_nonpos.mpr ha, sub_nonneg.mpr hb⟩
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hab (hx.sub hy) hz
  exact ⟨t, ht, sub_eq_zero.mp h⟩

/-- The initial strict label order persists on every collision-free interval. -/
theorem collision_free_order_preserved {a b : ℝ} (hab : a ≤ b) (x y : ℝ → ℝ)
    (hx : ContinuousOn x (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (ha : x a < y a) (hn : ∀ t ∈ Set.Icc a b, x t ≠ y t) : x b < y b := by
  by_contra! h
  obtain ⟨t, ht, he⟩ := crossing_forces_collision hab x y hx hy ha.le h
  exact hn t ht he

#print axioms crossing_forces_collision
#print axioms collision_free_order_preserved

end StacksFrontier.FiniteCounting
