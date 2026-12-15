import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Finite chart periods and primitive gluing

An oriented edge records the increment of a primitive between charts. Summing along
walks is discrete integration. Exact edge data have zero periods on closed walks.
Conversely, on a component with chosen root paths, closed periods are the only
obstruction. No finiteness or metric on the chart graph is required.
-/

namespace StacksFrontier.ChartPeriods

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- Integrate oriented edge data along a walk, in traversal order. -/
def integral (w : V → V → A) : {u v : V} → G.Walk u v → A
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + integral w p

theorem integral_append (w : V → V → A) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    integral w (p.append q) = integral w p + integral w q := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.append, integral, zero_add]
  | cons h p ih => simp only [SimpleGraph.Walk.append, integral, ih, add_assoc]

/-- Discrete Stokes in degree zero: an exact edge cochain telescopes to the boundary. -/
theorem integral_difference {w : V → V → A} (f : V → A)
    (hf : ∀ u v, G.Adj u v → w u v = f v - f u)
    {u v : V} (p : G.Walk u v) :
    integral w p = f v - f u := by
  induction p with
  | nil => simp only [integral, sub_self]
  | cons h p ih =>
    rw [integral, hf _ _ h, ih]
    abel

/-- Fundamental comparison residual: integrate the chosen root paths and compare
each edge with their difference. A zero residual gives an explicit primitive. -/
theorem exact_iff_comparison {w : V → V → A} {root : V}
    (path : ∀ v, G.Walk root v) :
    (∃ f : V → A, ∀ u v, G.Adj u v → w u v = f v - f u) ↔
      (∀ u v, G.Adj u v → integral w (path u) + w u v = integral w (path v)) := by
  constructor
  · rintro ⟨f, hf⟩ u v h
    rw [integral_difference f hf (path u), integral_difference f hf (path v), hf u v h]
    abel
  · intro h
    exact ⟨fun v => integral w (path v), fun u v huv =>
      eq_sub_of_add_eq (by simpa only [add_comm] using h u v huv)⟩

/-- Zero closed periods are sufficient as well as necessary. The reverse return walk
is common to both comparisons, so no separate antisymmetry axiom is needed. -/
theorem exact_iff_closed_periods {w : V → V → A} {root : V}
    (path : ∀ v, G.Walk root v) :
    (∃ f : V → A, ∀ u v, G.Adj u v → w u v = f v - f u) ↔
      (∀ v (p : G.Walk v v), integral w p = 0) := by
  constructor
  · rintro ⟨f, hf⟩ v p
    rw [integral_difference f hf p, sub_self]
  · intro h
    rw [exact_iff_comparison path]
    intro u v huv
    have h₁ := h root ((path u).append ((SimpleGraph.Walk.cons huv .nil).append (path v).reverse))
    have h₂ := h root ((path v).append (path v).reverse)
    simp only [integral_append, integral, add_zero, ← add_assoc] at h₁ h₂
    exact add_right_cancel (h₁.trans h₂.symm)

/-- Two primitives with the same edge data differ by one constant, fixed by the
root value. On a disconnected graph this applies separately to each component. -/
theorem primitive_offset {w : V → V → A} {root : V} (path : ∀ v, G.Walk root v)
    (f g : V → A)
    (hf : ∀ u v, G.Adj u v → w u v = f v - f u)
    (hg : ∀ u v, G.Adj u v → w u v = g v - g u)
    (v : V) : f v - g v = f root - g root := by
  have hh := (integral_difference f hf (path v)).symm.trans (integral_difference g hg (path v))
  calc
    f v - g v = (f v - f root) - (g v - g root) + (f root - g root) := by abel
    _ = f root - g root := by rw [hh, sub_self, zero_add]

end StacksFrontier.ChartPeriods

#print axioms StacksFrontier.ChartPeriods.integral_append
#print axioms StacksFrontier.ChartPeriods.integral_difference
#print axioms StacksFrontier.ChartPeriods.exact_iff_comparison
#print axioms StacksFrontier.ChartPeriods.exact_iff_closed_periods
#print axioms StacksFrontier.ChartPeriods.primitive_offset

