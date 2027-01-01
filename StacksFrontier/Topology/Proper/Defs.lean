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
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.Sheaves.Init
public import StacksFrontier.Topology.Maps.Proper

/-!
# Characterizations of proper maps of topological spaces

For a continuous map `f : X → Y` of topological spaces the following conditions all agree with
properness of `f`: being closed with quasi-compact fibres; being closed and quasi-proper;
being closed after every base change `Z × X → Z × Y`; and having a closed first projection out
of every topological fibre product `Z ×_Y X → Z`. No separation hypothesis is imposed on any
of the spaces involved. A quasi-compact subset is Mathlib's `IsCompact`, which assumes no
separation either, and quasi-properness is `StacksDraft.Topology.IsQuasiProperMap`
(Stacks 005O (3)).

## Main results

* `isProperMap_tfae`: the four conditions above are equivalent for a continuous map.

## Implementation notes

Bourbaki-properness is `StacksDraft.Topology.IsBourbakiProperMap` (Stacks 005O (2)) and
universal closedness is `StacksDraft.Topology.IsUniversallyClosedMap` (Stacks 005O (4)), both
used here at a single universe; the topological fibre product `Z ×_Y X` is Mathlib's
`Function.Pullback`.
-/

@[expose] public section

universe u

open StacksDraft.Topology (IsBourbakiProperMap IsQuasiProperMap IsUniversallyClosedMap)

/-! ### The main equivalence -/

/-- **Stacks 005R**.
Let `f : X → Y` be a continuous map between topological spaces. The following four
conditions are equivalent:

1. `f` is quasi-proper and closed.
2. `f` is Bourbaki-proper.
3. `f` is universally closed.
4. `f` is closed and the fibre `f⁻¹{y}` is quasi-compact for every `y : Y`.

Each condition is equivalent to Mathlib's `IsProperMap f`: (2) by
`StacksDraft.Topology.isProperMap_iff_isBourbakiProperMap`, and (3) by
`StacksDraft.Topology.IsUniversallyClosedMap.isProperMap` and
`IsProperMap.isUniversallyClosedMap`. -/
@[stacks 005R]
theorem isProperMap_tfae {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) :
    [IsQuasiProperMap f ∧ IsClosedMap f,
     IsBourbakiProperMap.{u, u, u} f,
     IsUniversallyClosedMap.{u, u, u} f,
     IsClosedMap f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})].TFAE := by
  -- Step (1) ↔ proper map.
  have h1_iff_proper : (IsQuasiProperMap f ∧ IsClosedMap f) ↔ IsProperMap f :=
    ⟨fun ⟨hqp, hcl⟩ => isProperMap_iff_isClosedMap_and_compact_fibers.mpr
        ⟨hf, hcl, fun y => hqp {y} isCompact_singleton⟩,
      fun hp => ⟨fun _ hV => hp.isCompact_preimage hV, hp.isClosedMap⟩⟩
  -- Step (4) ↔ proper map.
  have h4_iff_proper :
      (IsClosedMap f ∧ ∀ y, IsCompact (f ⁻¹' {y})) ↔ IsProperMap f := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    exact ⟨fun ⟨hcl, hfib⟩ => ⟨hf, hcl, hfib⟩, fun ⟨_, hcl, hfib⟩ => ⟨hcl, hfib⟩⟩
  -- Step (2) ↔ proper map.
  have h2_iff_proper : IsBourbakiProperMap.{u, u, u} f ↔ IsProperMap f :=
    (StacksDraft.Topology.isProperMap_iff_isBourbakiProperMap.trans (and_iff_right hf)).symm
  -- Step (3) ↔ proper map.
  have h3_iff_proper : IsUniversallyClosedMap.{u, u, u} f ↔ IsProperMap f :=
    ⟨fun h => h.isProperMap hf, fun h => h.isUniversallyClosedMap⟩
  tfae_have 1 ↔ 2 := h1_iff_proper.trans h2_iff_proper.symm
  tfae_have 2 ↔ 3 := h2_iff_proper.trans h3_iff_proper.symm
  tfae_have 1 ↔ 4 := h1_iff_proper.trans h4_iff_proper.symm
  tfae_finish
