module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.SheafOfFunctions
import StacksCore.Tactic.StacksAttribute

/-!
# Stacks 006X — The pointwise product of a family of sets is a sheaf

Stacks 006X constructs a sheaf of sets from a family of sets `(A x)` indexed by the points of a
topological space `X`: the presheaf `Π` with `Π(U) = ∏_{x ∈ U} A x` and restriction sending
`(a_x)_{x ∈ U}` to `(a_x)_{x ∈ V}` for `V ⊆ U`.

## Main results

* Mathlib's `TopCat.Presheaf.toTypes_isSheaf`, tagged here: `TopCat.presheafToTypes X A`, whose
  sections over `U` are the dependent functions `∀ x : U, A x`, is a sheaf.
-/

@[expose] public section

-- The pointwise product presheaf `Π(U) = ∏_{x ∈ U} A x` of a family of sets `A : X → Type u`,
-- encoded as `TopCat.presheafToTypes X A`, is a sheaf of sets.
add_to_stacks 006X TopCat.Presheaf.toTypes_isSheaf

