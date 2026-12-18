module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
/-! Exact integer normal-form witnesses for four fixed exponent matrices.
No general Smith normal-form theory or transcendence premise is asserted. -/
@[expose] public section
namespace StacksFrontier.Examples.MonomialSmithPins
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
def pin (u m v : M) (n : ℤ) : Prop :=
  u*m*v = !![1,0;0,n] ∧ u.det*u.det=1 ∧ v.det*v.det=1
theorem square_mixed : pin !![0,-1;1,2] !![0,2;2,-1] !![0,1;1,2] 4 := by unfold pin; decide +kernel
theorem square_pi : pin !![0,1;1,0] !![0,2;1,0] (1:M) 2 := by unfold pin; decide +kernel
theorem square_period : pin !![1,0;2,-1] !![1,0;2,-1] (1:M) 1 := by unfold pin; decide +kernel
theorem hex_period : pin !![1,0;1,1] !![0,1;3,-1] !![0,1;1,0] 3 := by unfold pin; decide +kernel
end StacksFrontier.Examples.MonomialSmithPins
