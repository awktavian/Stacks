module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

public section

namespace StacksFrontier.FiniteCounting

variable {X : Type*}

noncomputable def evenImage (τ : X → X) (K : X → X → ℝ) (x y : X) : ℝ :=
  (K x y + K x (τ y)) / 2

noncomputable def oddImage (τ : X → X) (K : X → X → ℝ) (x y : X) : ℝ :=
  (K x y - K x (τ y)) / 2

theorem imageKernel_recovers (τ : X → X) (K : X → X → ℝ) (x y : X) :
    evenImage τ K x y + oddImage τ K x y = K x y := by
  unfold evenImage oddImage
  ring

theorem imageKernel_source (τ : X → X) (hτ : Function.Involutive τ)
    (K : X → X → ℝ) (x y : X) :
    evenImage τ K x (τ y) = evenImage τ K x y ∧
    oddImage τ K x (τ y) = -oddImage τ K x y := by
  unfold evenImage oddImage
  rw [hτ y]
  constructor <;> ring

theorem imageKernel_target (τ : X → X) (hτ : Function.Involutive τ)
    (K : X → X → ℝ) (hK : ∀ x y, K (τ x) (τ y) = K x y) (x y : X) :
    evenImage τ K (τ x) y = evenImage τ K x y ∧
    oddImage τ K (τ x) y = -oddImage τ K x y := by
  have hxy : K (τ x) y = K x (τ y) := by simpa only [hτ y] using hK x (τ y)
  unfold evenImage oddImage
  rw [hxy, hK x y]
  constructor <;> ring

theorem oddImage_fixed_point (τ : X → X) (K : X → X → ℝ) (x y : X)
    (hy : τ y = y) : oddImage τ K x y = 0 := by
  simp [oddImage, hy]

#print axioms imageKernel_recovers
#print axioms imageKernel_source
#print axioms imageKernel_target
#print axioms oddImage_fixed_point

end StacksFrontier.FiniteCounting
