module

public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace StacksFrontier.Examples.TranscendentalParity
open Polynomial

theorem parity_decode {K A : Type*} [Field K] [Field A] [Algebra K A]
    {t : A} (ht : Transcendental K t) (h2 : (2 : A) ≠ 0)
    (e o e' o' : K[X])
    (hp : aeval (t^2) e + t * aeval (t^2) o =
      aeval (t^2) e' + t * aeval (t^2) o')
    (hm : aeval (t^2) e - t * aeval (t^2) o =
      aeval (t^2) e' - t * aeval (t^2) o') :
    e = e' ∧ o = o' := by
  have inj := transcendental_iff_injective.mp (ht.pow (n := 2) (by decide))
  have he : 2 * (aeval (t^2) e - aeval (t^2) e') = 0 := by
    linear_combination hp + hm
  have ho : (2*t) * (aeval (t^2) o - aeval (t^2) o') = 0 := by
    linear_combination hp - hm
  exact ⟨inj (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h2)),
    inj (sub_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left (mul_ne_zero h2 ht.ne_zero)))⟩

#print axioms parity_decode

/-- Pointwise scalar packets collide in characteristic two: the two outputs
cannot distinguish an even amplitude from a weighted odd amplitude. This does
not assert a collision of formal polynomial evaluations at a transcendental. -/
theorem charTwoPointwiseCollision :
    ((1 + 0 : ZMod 2), (1 - 0 : ZMod 2)) =
      ((0 + 1 : ZMod 2), (0 - 1 : ZMod 2)) := by decide

#print axioms charTwoPointwiseCollision
end StacksFrontier.Examples.TranscendentalParity
