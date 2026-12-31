module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic

@[expose] public section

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

/-!
## Gauge invariance, fundamental-cycle peeling, and two-sided holonomy optimality

We extend the discrete Stokes characterization above in three stages:
1. Over any additive abelian group `A`, exact edge data are skew-symmetric, closed periods
   are gauge-invariant under coboundary shifts `δf(u, v) = f v - f u`, and every walk
   integral splits into a spanning-tree difference plus a sum of fundamental-cycle residuals.
2. Over `ℝ`, every closed walk `p` gives a universal lower bound
   `|integral w p| / p.length ≤ ε` on the `L∞` coboundary approximation error `ε`
   (weak duality), while spanning-tree peeling bounds the defect by the off-tree chord count.
3. On the discrete circle `C_n` (`n ≥ 3`) and the 2D discrete torus `T_{m,n} = C_m □ C_n`
   (`m, n ≥ 3`), the dual holonomy lower bounds are **exact** (strong two-sided optimality):
   explicit harmonic potentials attain `|cyclePeriod| / n` on `C_n` and
   `max (|horizPeriod| / m) (|vertPeriod| / n)` on every flat cochain on `T_{m,n}`, while an
   explicit single-plaquette vortex attains the local curvature bound `|plaquetteCurl| / 4 = 1`
   and separates local curl from global winding periods by a factor of `m`.
-/

/-- Transporting a walk along endpoint equalities leaves its integral unchanged. -/
theorem integral_copy (w : V → V → A) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    integral w (p.copy hu hv) = integral w p := by
  subst hu
  subst hv
  rfl

/-- Exact edge data are necessarily skew-symmetric on adjacent vertices. -/
theorem exact_imp_skew {w : V → V → A}
    (hex : ∃ f : V → A, ∀ u v, G.Adj u v → w u v = f v - f u) :
    ∀ u v, G.Adj u v → w v u = -w u v := by
  rcases hex with ⟨f, hf⟩
  intro u v huv
  rw [hf v u huv.symm, hf u v huv]
  abel

/-- Reversing a walk negates its integral whenever the edge data are skew-symmetric. -/
theorem integral_reverse {w : V → V → A}
    (hskew : ∀ u v, G.Adj u v → w v u = -w u v)
    {u v : V} (p : G.Walk u v) :
    integral w p.reverse = -integral w p := by
  induction p with
  | nil => simp [integral]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, integral_append, ih]
    simp only [integral, add_zero, hskew _ _ h]
    abel

/-- Shifting edge data by a coboundary `f v - f u` shifts every walk integral by `f v - f u`. -/
theorem integral_add_coboundary (w : V → V → A) (f : V → A)
    {u v : V} (p : G.Walk u v) :
    integral (fun x y => w x y + (f y - f x)) p = integral w p + (f v - f u) := by
  induction p with
  | nil => simp [integral]
  | cons h p ih =>
    rw [integral, integral, ih]
    abel

/-- Subtracting a coboundary `f v - f u` shifts every walk integral by `-(f v - f u)`. -/
theorem integral_sub_coboundary (w : V → V → A) (f : V → A)
    {u v : V} (p : G.Walk u v) :
    integral (fun x y => w x y - (f y - f x)) p = integral w p - (f v - f u) := by
  induction p with
  | nil => simp [integral]
  | cons h p ih =>
    rw [integral, integral, ih]
    abel

/-- Closed-walk periods are invariant under adding any coboundary gauge shift. -/
theorem integral_add_coboundary_closed (w : V → V → A) (f : V → A)
    {v : V} (p : G.Walk v v) :
    integral (fun x y => w x y + (f y - f x)) p = integral w p := by
  rw [integral_add_coboundary, sub_self, add_zero]

/-- Closed-walk periods are invariant under subtracting any coboundary gauge shift. -/
theorem integral_sub_coboundary_closed (w : V → V → A) (f : V → A)
    {v : V} (p : G.Walk v v) :
    integral (fun x y => w x y - (f y - f x)) p = integral w p := by
  rw [integral_sub_coboundary, sub_self, sub_zero]

/-- Fundamental-cycle residual of an oriented edge `(u, v)` relative to chosen root paths. -/
def cycleResidual {root : V} (path : ∀ v, G.Walk root v) (w : V → V → A) (u v : V) : A :=
  integral w (path u) + w u v - integral w (path v)

/-- Sum of fundamental-cycle residuals along a walk. -/
def walkResidualSum {root : V} (path : ∀ v, G.Walk root v) (w : V → V → A) :
    {u v : V} → G.Walk u v → A
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => cycleResidual path w u v + walkResidualSum path w p

theorem walkResidualSum_append {root : V} (path : ∀ v, G.Walk root v) (w : V → V → A)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    walkResidualSum path w (p.append q) =
      walkResidualSum path w p + walkResidualSum path w q := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.append, walkResidualSum, zero_add]
  | cons _ p ih => simp only [SimpleGraph.Walk.append, walkResidualSum, ih, add_assoc]

/-- Spanning-tree peeling identity: every walk integral splits into the root-path potential
difference plus the accumulated fundamental-cycle residuals along the walk. -/
theorem integral_eq_tree_add_residualSum {root : V} (path : ∀ v, G.Walk root v)
    (w : V → V → A) {u v : V} (p : G.Walk u v) :
    integral w p = (integral w (path v) - integral w (path u)) + walkResidualSum path w p := by
  induction p with
  | nil => simp [integral, walkResidualSum]
  | cons _ p ih =>
    rw [integral, walkResidualSum, ih]
    unfold cycleResidual
    abel

/-- On any closed walk, the tree potential telescopes away and the period equals the sum
of fundamental-cycle residuals. -/
theorem integral_closed_eq_residualSum {root : V} (path : ∀ v, G.Walk root v)
    (w : V → V → A) {v : V} (p : G.Walk v v) :
    integral w p = walkResidualSum path w p := by
  rw [integral_eq_tree_add_residualSum path w p, sub_self, zero_add]

theorem exact_iff_cycleResidual_zero {w : V → V → A} {root : V}
    (path : ∀ v, G.Walk root v) :
    (∃ f : V → A, ∀ u v, G.Adj u v → w u v = f v - f u) ↔
      (∀ u v, G.Adj u v → cycleResidual path w u v = 0) := by
  rw [exact_iff_comparison path]
  constructor <;> intro h u v huv
  · unfold cycleResidual
    rw [h u v huv, sub_self]
  · exact sub_eq_zero.mp (h u v huv)

section RealBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Walk-length upper bound for real-valued edge data with uniform bound `M`. -/
theorem abs_integral_le_mul_length {w : V → V → ℝ} {M : ℝ}
    (hM : ∀ u v, G.Adj u v → |w u v| ≤ M) {u v : V} (p : G.Walk u v) :
    |integral w p| ≤ M * (p.length : ℝ) := by
  induction p with
  | nil => simp [integral]
  | cons h p ih =>
    rw [integral, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    calc
      |w _ _ + integral w p| ≤ |w _ _| + |integral w p| := abs_add_le _ _
      _ ≤ M + M * (p.length : ℝ) := add_le_add (hM _ _ h) ih
      _ = M * (p.length : ℝ) + M := add_comm _ _

/-- Any exact primitive with `M`-bounded edge increments is `M`-Lipschitz in walk length. -/
theorem abs_primitive_sub_le_mul_length {w : V → V → ℝ} {f : V → ℝ} {M : ℝ}
    (hf : ∀ u v, G.Adj u v → w u v = f v - f u)
    (hM : ∀ u v, G.Adj u v → |w u v| ≤ M) {u v : V} (p : G.Walk u v) :
    |f v - f u| ≤ M * (p.length : ℝ) := by
  rw [← integral_difference f hf p]
  exact abs_integral_le_mul_length hM p

/-- Number of edges along a walk belonging to a designated off-tree chord predicate. -/
def chordCount (isChord : V → V → Prop) [DecidableRel isChord] :
    {u v : V} → G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => (if isChord u v then 1 else 0) + chordCount isChord p

theorem chordCount_le_length (isChord : V → V → Prop) [DecidableRel isChord]
    {u v : V} (p : G.Walk u v) :
    chordCount isChord p ≤ p.length := by
  induction p with
  | nil => simp [chordCount]
  | cons _ p ih =>
    simp only [chordCount, SimpleGraph.Walk.length_cons]
    split_ifs <;> omega

/-- Peeling bound: spanning-tree edges with zero residual contribute nothing, so walk
residual error scales with the off-tree chord count rather than total walk length. -/
theorem abs_walkResidualSum_le_mul_chordCount {root : V} (path : ∀ v, G.Walk root v)
    {w : V → V → ℝ} (isChord : V → V → Prop) [DecidableRel isChord] {ε : ℝ}
    (htree : ∀ u v, G.Adj u v → ¬ isChord u v → cycleResidual path w u v = 0)
    (hchord : ∀ u v, G.Adj u v → isChord u v → |cycleResidual path w u v| ≤ ε)
    {u v : V} (p : G.Walk u v) :
    |walkResidualSum path w p| ≤ ε * (chordCount isChord p : ℝ) := by
  induction p with
  | nil => simp [walkResidualSum, chordCount]
  | @cons u' v' _ h p ih =>
    rw [walkResidualSum, chordCount]
    by_cases hc : isChord u' v'
    · simp only [hc, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      calc
        |cycleResidual path w u' v' + walkResidualSum path w p|
            ≤ |cycleResidual path w u' v'| + |walkResidualSum path w p| := abs_add_le _ _
        _ ≤ ε + ε * (chordCount isChord p : ℝ) := add_le_add (hchord u' v' h hc) ih
    · simp only [hc, ↓reduceIte, zero_add]
      rw [htree u' v' h hc, zero_add]
      exact ih

/-- Closed-walk period bound by off-tree chord count. -/
theorem abs_integral_closed_le_mul_chordCount {root : V} (path : ∀ v, G.Walk root v)
    {w : V → V → ℝ} (isChord : V → V → Prop) [DecidableRel isChord] {ε : ℝ}
    (htree : ∀ u v, G.Adj u v → ¬ isChord u v → cycleResidual path w u v = 0)
    (hchord : ∀ u v, G.Adj u v → isChord u v → |cycleResidual path w u v| ≤ ε)
    {v : V} (p : G.Walk v v) :
    |integral w p| ≤ ε * (chordCount isChord p : ℝ) := by
  rw [integral_closed_eq_residualSum path w p]
  exact abs_walkResidualSum_le_mul_chordCount path isChord htree hchord p

/-- **Universal dual holonomy lower bound (weak duality):** if a real 1-cochain `w` lies
within `L∞` distance `ε` of some coboundary `δf`, then every closed walk `p` satisfies
`|integral w p| ≤ ε * p.length`. -/
theorem holonomy_lower_bound {w : V → V → ℝ} {f : V → ℝ} {ε : ℝ}
    (hε : ∀ u v, G.Adj u v → |w u v - (f v - f u)| ≤ ε)
    {v : V} (p : G.Walk v v) :
    |integral w p| ≤ ε * (p.length : ℝ) := by
  rw [← integral_sub_coboundary_closed w f p]
  exact abs_integral_le_mul_length hε p

/-- Mean-holonomy form of the universal lower bound for any nonempty closed walk. -/
theorem holonomy_mean_lower_bound {w : V → V → ℝ} {f : V → ℝ} {ε : ℝ}
    (hε : ∀ u v, G.Adj u v → |w u v - (f v - f u)| ≤ ε)
    {v : V} (p : G.Walk v v) (hlen : 0 < p.length) :
    |integral w p| / (p.length : ℝ) ≤ ε := by
  have hpos : (0 : ℝ) < (p.length : ℝ) := by exact_mod_cast hlen
  exact (div_le_iff₀ hpos).mpr (holonomy_lower_bound hε p)

/-- Obstruction form: no coboundary can approximate `w` within any `ε` strictly below
the mean holonomy `|integral w p| / p.length` of any closed walk `p`. -/
theorem not_coboundary_approx_of_holonomy {w : V → V → ℝ} {ε : ℝ}
    {v : V} (p : G.Walk v v) (hgt : ε * (p.length : ℝ) < |integral w p|) :
    ¬ ∃ f : V → ℝ, ∀ u v, G.Adj u v → |w u v - (f v - f u)| ≤ ε := by
  rintro ⟨f, hf⟩
  linarith [holonomy_lower_bound hf p]

/-- Immediate 2-step obstruction from skew-symmetry defect on a single edge. -/
theorem non_skew_lower_bound {w : V → V → ℝ} {f : V → ℝ} {ε : ℝ}
    (hε : ∀ u v, G.Adj u v → |w u v - (f v - f u)| ≤ ε)
    {u v : V} (huv : G.Adj u v) :
    |w u v + w v u| / 2 ≤ ε := by
  let p : G.Walk u u := .cons huv (.cons huv.symm .nil)
  have hbound := holonomy_lower_bound hε p
  simp only [p, integral, add_zero, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil] at hbound
  push_cast at hbound
  linarith

end RealBounds

/-!
## Exact two-sided optimality on the discrete circle `C_n` (`n ≥ 3`)
-/

section CycleSharpness

open scoped BigOperators

private lemma zmod_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma zmod_add_one_ne_self {n : ℕ} (hn : 3 ≤ n) (u : ZMod n) : u + 1 ≠ u := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by
    have := congrArg (fun x => x - u) h
    simpa using this
  exact zmod_one_ne_zero hn h1

private lemma zmod_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have := congrArg (fun x => x + 1) h
    simpa [one_add_one_eq_two] using this
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The `n`-cycle graph `C_n` on `ZMod n` for `n ≥ 3`. -/
def cycleGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (ZMod n) where
  Adj u v := v = u + 1 ∨ u = v + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact zmod_add_one_ne_self hn u h.symm
    · exact zmod_add_one_ne_self hn u h.symm⟩

/-- Total oriented period around the `n`-cycle `C_n`. -/
def cyclePeriod (n : ℕ) (w : ZMod n → ZMod n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, w (k : ZMod n) ((k + 1 : ℕ) : ZMod n)

/-- Directed forward arc `0 → 1 → ... → k` on `C_n`. -/
def cycleArc (n : ℕ) (hn : 3 ≤ n) : (k : ℕ) → (cycleGraph n hn).Walk (0 : ZMod n) (k : ZMod n)
  | 0 => SimpleGraph.Walk.nil.copy rfl Nat.cast_zero.symm
  | k + 1 =>
    (cycleArc n hn k).append
      (.cons (v := ((k + 1 : ℕ) : ZMod n)) (Or.inl (by push_cast; rfl)) .nil)

theorem cycleArc_length (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    (cycleArc n hn k).length = k := by
  induction k with
  | zero => simp [cycleArc]
  | succ k ih =>
    simp [cycleArc, SimpleGraph.Walk.length_append, ih]
    rfl

theorem integral_cycleArc (n : ℕ) (hn : 3 ≤ n) (w : ZMod n → ZMod n → ℝ) (k : ℕ) :
    integral w (cycleArc n hn k) =
      ∑ i ∈ Finset.range k, w (i : ZMod n) ((i + 1 : ℕ) : ZMod n) := by
  induction k with
  | zero => simp [cycleArc, integral_copy, integral]
  | succ k ih =>
    rw [cycleArc, integral_append, ih, Finset.sum_range_succ]
    simp [integral]

/-- Canonical closed walk of length `n` winding once around `C_n`. -/
def cycleWalk (n : ℕ) (hn : 3 ≤ n) : (cycleGraph n hn).Walk (0 : ZMod n) (0 : ZMod n) :=
  (cycleArc n hn n).copy rfl (ZMod.natCast_self n)

theorem cycleWalk_length (n : ℕ) (hn : 3 ≤ n) : (cycleWalk n hn).length = n := by
  rw [cycleWalk, SimpleGraph.Walk.length_copy, cycleArc_length]

theorem integral_cycleWalk (n : ℕ) (hn : 3 ≤ n) (w : ZMod n → ZMod n → ℝ) :
    integral w (cycleWalk n hn) = cyclePeriod n w := by
  rw [cycleWalk, integral_copy, integral_cycleArc, cyclePeriod]

/-- Explicit harmonic potential on `C_n` distributing the total period uniformly across all `n`
edges so every edge carries exact residual `cyclePeriod n w / n`. -/
noncomputable def cycleHarmonicPotential (n : ℕ) (w : ZMod n → ZMod n → ℝ) (v : ZMod n) : ℝ :=
  ∑ i ∈ Finset.range v.val,
    (w (i : ZMod n) ((i + 1 : ℕ) : ZMod n) - cyclePeriod n w / (n : ℝ))

/-- On every forward edge `(u, u + 1)` of `C_n`, the harmonic potential achieves the exact
uniform residual `cyclePeriod n w / n` (including across the wrap-around seam `n - 1 → 0`). -/
theorem cycleHarmonicPotential_step {n : ℕ} (hn : 3 ≤ n) (w : ZMod n → ZMod n → ℝ) (u : ZMod n) :
    w u (u + 1) -
        (cycleHarmonicPotential n w (u + 1) - cycleHarmonicPotential n w u) =
      cyclePeriod n w / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hu_lt : u.val < n := u.val_lt
  have h1_val : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu_cast : ((u.val : ℕ) : ZMod n) = u := ZMod.natCast_zmod_val u
  have hu1_cast : ((u.val + 1 : ℕ) : ZMod n) = u + 1 := by
    push_cast
    rw [hu_cast]
  by_cases hwrap : u.val + 1 < n
  · have hv : (u + 1).val = u.val + 1 := by
      rw [ZMod.val_add, h1_val, Nat.mod_eq_of_lt hwrap]
    unfold cycleHarmonicPotential
    rw [hv, Finset.sum_range_succ, hu_cast, hu1_cast]
    ring
  · have hu_eq : u.val + 1 = n := by omega
    have hv : (u + 1).val = 0 := by
      rw [ZMod.val_add, h1_val, hu_eq, Nat.mod_self]
    have hsplit : cyclePeriod n w =
        (∑ i ∈ Finset.range u.val, w (i : ZMod n) ((i + 1 : ℕ) : ZMod n)) +
          w u (u + 1) := by
      unfold cyclePeriod
      have hrange : Finset.range n = Finset.range (u.val + 1) := by rw [hu_eq]
      rw [hrange, Finset.sum_range_succ, hu_cast, hu1_cast]
    unfold cycleHarmonicPotential
    rw [hv, Finset.range_zero, Finset.sum_empty, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_eq :
        (∑ i ∈ Finset.range u.val, w (i : ZMod n) ((i + 1 : ℕ) : ZMod n)) =
          cyclePeriod n w - w u (u + 1) := by
      linarith
    rw [hsum_eq]
    have hu_real : (u.val : ℝ) = (n : ℝ) - 1 := by
      have : (u.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hu_eq
      linarith
    rw [hu_real]
    field_simp [ne_of_gt hn_pos]
    ring

/-- **Exact two-sided `L∞` optimality on the discrete circle `C_n` (`n ≥ 3`):**
a skew-symmetric 1-cochain `w` admits a potential `f` with `|w - δf| ≤ ε` on every edge
**if and only if** `|cyclePeriod n w| / n ≤ ε`. The harmonic potential attains equality
on every single edge. -/
theorem cycle_coboundary_approx_iff {n : ℕ} (hn : 3 ≤ n) {w : ZMod n → ZMod n → ℝ}
    (hskew : ∀ u v, (cycleGraph n hn).Adj u v → w v u = -w u v) (ε : ℝ) :
    (∃ f : ZMod n → ℝ, ∀ u v, (cycleGraph n hn).Adj u v → |w u v - (f v - f u)| ≤ ε) ↔
      |cyclePeriod n w| / (n : ℝ) ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rintro ⟨f, hf⟩
    have hlow := holonomy_mean_lower_bound hf (cycleWalk n hn) (by rw [cycleWalk_length]; omega)
    simpa [integral_cycleWalk, cycleWalk_length] using hlow
  · intro hε
    refine ⟨cycleHarmonicPotential n w, ?_⟩
    intro u v huv
    rcases huv with rfl | rfl
    · rw [cycleHarmonicPotential_step hn w u, abs_div, abs_of_pos hn_pos]
      exact hε
    · have hrev : w (v + 1) v = -w v (v + 1) := hskew v (v + 1) (Or.inl rfl)
      have hstep := cycleHarmonicPotential_step hn w v
      have hneg :
          w (v + 1) v -
              (cycleHarmonicPotential n w v - cycleHarmonicPotential n w (v + 1)) =
            -(cyclePeriod n w / (n : ℝ)) := by
        rw [hrev]
        linarith
      rw [hneg, abs_neg, abs_div, abs_of_pos hn_pos]
      exact hε

/-- Exact gluing criterion on `C_n`: a skew-symmetric 1-cochain is exact iff its total
period vanishes. -/
theorem cycle_exact_iff_period_zero {n : ℕ} (hn : 3 ≤ n) {w : ZMod n → ZMod n → ℝ}
    (hskew : ∀ u v, (cycleGraph n hn).Adj u v → w v u = -w u v) :
    (∃ f : ZMod n → ℝ, ∀ u v, (cycleGraph n hn).Adj u v → w u v = f v - f u) ↔
      cyclePeriod n w = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h0 := cycle_coboundary_approx_iff hn hskew 0
  constructor
  · rintro ⟨f, hf⟩
    have hle : |cyclePeriod n w| / (n : ℝ) ≤ 0 :=
      h0.mp ⟨f, fun u v huv => by rw [hf u v huv, sub_self, abs_zero]⟩
    have hnonneg : 0 ≤ |cyclePeriod n w| / (n : ℝ) := div_nonneg (abs_nonneg _) (le_of_lt hn_pos)
    have hzero : |cyclePeriod n w| / (n : ℝ) = 0 := le_antisymm hle hnonneg
    exact abs_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hn_pos))
  · intro hp
    have hle : |cyclePeriod n w| / (n : ℝ) ≤ 0 := by simp [hp]
    obtain ⟨f, hf⟩ := h0.mpr hle
    exact ⟨f, fun u v huv => sub_eq_zero.mp (abs_nonpos_iff.mp (hf u v huv))⟩

/-- Constant-flux harmonic witness on `C_n`: `+c` on forward steps, `-c` on backward steps. -/
def cycleUniformForm (n : ℕ) (c : ℝ) (u v : ZMod n) : ℝ :=
  if v = u + 1 then c else if u = v + 1 then -c else 0

theorem cycleUniformForm_skew {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    ∀ u v, (cycleGraph n hn).Adj u v → cycleUniformForm n c v u = -cycleUniformForm n c u v := by
  intro u v huv
  have hne : ∀ x : ZMod n, x ≠ x + 1 + 1 := by
    intro x hx
    have h2 : (1 : ZMod n) = -1 := by
      have : (1 : ZMod n) + 1 = 0 := by
        have hsub := congrArg (fun z => z - x) hx
        simpa [add_assoc] using hsub.symm
      exact eq_neg_of_add_eq_zero_left this
    exact zmod_one_ne_neg_one hn h2
  rcases huv with rfl | rfl
  · have hnot : u ≠ u + 1 + 1 := hne u
    simp [cycleUniformForm, hnot]
  · have hnot : v ≠ v + 1 + 1 := hne v
    simp [cycleUniformForm, hnot]

/-- Extremal attainment on `C_n`: `cycleUniformForm n c` has period `n * c`, attains exact
`L∞` distance `|c|` via the zero potential, and admits no approximation below `|c|`. -/
theorem cycleUniformForm_sharp {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    cyclePeriod n (cycleUniformForm n c) = (n : ℝ) * c ∧
      (∀ ε : ℝ,
        (∃ f : ZMod n → ℝ,
          ∀ u v, (cycleGraph n hn).Adj u v →
            |cycleUniformForm n c u v - (f v - f u)| ≤ ε) ↔ |c| ≤ ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hper : cyclePeriod n (cycleUniformForm n c) = (n : ℝ) * c := by
    unfold cyclePeriod cycleUniformForm
    have hterm : ∀ k : ℕ, (((k + 1 : ℕ) : ZMod n) = (k : ZMod n) + 1) := by
      intro k; push_cast; rfl
    simp [hterm]
  refine ⟨hper, fun ε => ?_⟩
  rw [cycle_coboundary_approx_iff hn (cycleUniformForm_skew hn c) ε, hper, abs_mul,
    abs_of_pos hn_pos, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]

end CycleSharpness

/-!
## Exact two-sided discrete Hodge `L∞` optimality on the 2D torus `T_{m,n} = C_m □ C_n`
-/

section TorusSharpness

open scoped BigOperators

/-- The 2D discrete torus graph `T_{m,n} = C_m □ C_n` on `ZMod m × ZMod n` (`m, n ≥ 3`). -/
def torusGraph (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) : SimpleGraph (ZMod m × ZMod n) where
  Adj p q :=
    ((cycleGraph m hm).Adj p.1 q.1 ∧ p.2 = q.2) ∨
      (p.1 = q.1 ∧ (cycleGraph n hn).Adj p.2 q.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (cycleGraph m hm).loopless.irrefl p.1 h1
    · exact (cycleGraph n hn).loopless.irrefl p.2 h2⟩

/-- Elementary 4-cycle plaquette curl at `(i, j)` on `T_{m,n}`. -/
def plaquetteCurl (m n : ℕ) (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ)
    (i : ZMod m) (j : ZMod n) : ℝ :=
  w (i, j) (i + 1, j) + w (i + 1, j) (i + 1, j + 1) +
    w (i + 1, j + 1) (i, j + 1) + w (i, j + 1) (i, j)

/-- Closed 4-step walk around the elementary plaquette anchored at `(i, j)`. -/
def plaquetteWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) (j : ZMod n) :
    (torusGraph m n hm hn).Walk (i, j) (i, j) :=
  .cons (v := (i + 1, j)) (Or.inl ⟨Or.inl rfl, rfl⟩)
    (.cons (v := (i + 1, j + 1)) (Or.inr ⟨rfl, Or.inl rfl⟩)
      (.cons (v := (i, j + 1)) (Or.inl ⟨Or.inr rfl, rfl⟩)
        (.cons (v := (i, j)) (Or.inr ⟨rfl, Or.inr rfl⟩) .nil)))

theorem plaquetteWalk_length (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) (j : ZMod n) :
    (plaquetteWalk m n hm hn i j).length = 4 := rfl

theorem integral_plaquetteWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (i : ZMod m) (j : ZMod n) :
    integral w (plaquetteWalk m n hm hn i j) = plaquetteCurl m n w i j := by
  simp only [plaquetteWalk, integral, plaquetteCurl, add_zero, add_assoc]

/-- **Sharp local curvature lower bound on `T_{m,n}`:** every elementary plaquette `(i, j)`
imposes `|plaquetteCurl w i j| / 4 ≤ ε` on any `ε`-approximate coboundary. -/
theorem plaquette_lower_bound {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ} {f : ZMod m × ZMod n → ℝ} {ε : ℝ}
    (hε : ∀ u v, (torusGraph m n hm hn).Adj u v → |w u v - (f v - f u)| ≤ ε)
    (i : ZMod m) (j : ZMod n) :
    |plaquetteCurl m n w i j| / 4 ≤ ε := by
  have hlow := holonomy_mean_lower_bound hε (plaquetteWalk m n hm hn i j)
    (by rw [plaquetteWalk_length]; omega)
  simpa [integral_plaquetteWalk, plaquetteWalk_length] using hlow

/-- Horizontal winding period of `w` along row `j` on `T_{m,n}`. -/
def horizPeriod (m n : ℕ) (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (j : ZMod n) : ℝ :=
  ∑ k ∈ Finset.range m, w ((k : ZMod m), j) (((k + 1 : ℕ) : ZMod m), j)

/-- Vertical winding period of `w` along column `i` on `T_{m,n}`. -/
def vertPeriod (m n : ℕ) (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (i : ZMod m) : ℝ :=
  ∑ l ∈ Finset.range n, w (i, (l : ZMod n)) (i, ((l + 1 : ℕ) : ZMod n))

/-- Horizontal arc `(0, j) → ... → (k, j)` on `T_{m,n}`. -/
def horizArc (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (j : ZMod n) :
    (k : ℕ) → (torusGraph m n hm hn).Walk ((0 : ZMod m), j) ((k : ZMod m), j)
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1 =>
    (horizArc m n hm hn j k).append
      (.cons (v := (((k + 1 : ℕ) : ZMod m), j))
        (Or.inl ⟨Or.inl (by push_cast; rfl), rfl⟩) .nil)

theorem horizArc_length (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (j : ZMod n) (k : ℕ) :
    (horizArc m n hm hn j k).length = k := by
  induction k with
  | zero => simp [horizArc]
  | succ k ih =>
    simp [horizArc, SimpleGraph.Walk.length_append, ih]
    rfl

theorem integral_horizArc (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (j : ZMod n) (k : ℕ) :
    integral w (horizArc m n hm hn j k) =
      ∑ i ∈ Finset.range k, w ((i : ZMod m), j) (((i + 1 : ℕ) : ZMod m), j) := by
  induction k with
  | zero => simp [horizArc, integral_copy, integral]
  | succ k ih =>
    rw [horizArc, integral_append, ih, Finset.sum_range_succ]
    simp [integral]

/-- Closed horizontal winding walk of length `m` along row `j`. -/
def horizWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (j : ZMod n) :
    (torusGraph m n hm hn).Walk ((0 : ZMod m), j) ((0 : ZMod m), j) :=
  (horizArc m n hm hn j m).copy rfl (by rw [ZMod.natCast_self])

theorem horizWalk_length (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (j : ZMod n) :
    (horizWalk m n hm hn j).length = m := by
  rw [horizWalk, SimpleGraph.Walk.length_copy, horizArc_length]

theorem integral_horizWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (j : ZMod n) :
    integral w (horizWalk m n hm hn j) = horizPeriod m n w j := by
  rw [horizWalk, integral_copy, integral_horizArc, horizPeriod]

/-- Vertical arc `(i, 0) → ... → (i, l)` on `T_{m,n}`. -/
def vertArc (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) :
    (l : ℕ) → (torusGraph m n hm hn).Walk (i, (0 : ZMod n)) (i, (l : ZMod n))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | l + 1 =>
    (vertArc m n hm hn i l).append
      (.cons (v := (i, ((l + 1 : ℕ) : ZMod n)))
        (Or.inr ⟨rfl, Or.inl (by push_cast; rfl)⟩) .nil)

theorem vertArc_length (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) (l : ℕ) :
    (vertArc m n hm hn i l).length = l := by
  induction l with
  | zero => simp [vertArc]
  | succ l ih =>
    simp [vertArc, SimpleGraph.Walk.length_append, ih]
    rfl

theorem integral_vertArc (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (i : ZMod m) (l : ℕ) :
    integral w (vertArc m n hm hn i l) =
      ∑ r ∈ Finset.range l, w (i, (r : ZMod n)) (i, ((r + 1 : ℕ) : ZMod n)) := by
  induction l with
  | zero => simp [vertArc, integral_copy, integral]
  | succ l ih =>
    rw [vertArc, integral_append, ih, Finset.sum_range_succ]
    simp [integral]

/-- Closed vertical winding walk of length `n` along column `i`. -/
def vertWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) :
    (torusGraph m n hm hn).Walk (i, (0 : ZMod n)) (i, (0 : ZMod n)) :=
  (vertArc m n hm hn i n).copy rfl (by rw [ZMod.natCast_self])

theorem vertWalk_length (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (i : ZMod m) :
    (vertWalk m n hm hn i).length = n := by
  rw [vertWalk, SimpleGraph.Walk.length_copy, vertArc_length]

theorem integral_vertWalk (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (i : ZMod m) :
    integral w (vertWalk m n hm hn i) = vertPeriod m n w i := by
  rw [vertWalk, integral_copy, integral_vertArc, vertPeriod]

/-- On a flat (zero-plaquette-curl) skew-symmetric 1-cochain, the difference of vertical
partial integrals across adjacent columns `i` and `i + 1` telescopes to the horizontal
edge difference at height `l` minus height `0`. -/
theorem flat_vertical_strip_telescope {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ}
    (hskew : ∀ u v, (torusGraph m n hm hn).Adj u v → w v u = -w u v)
    (hflat : ∀ i j, plaquetteCurl m n w i j = 0)
    (i : ZMod m) (l : ℕ) :
    (∑ r ∈ Finset.range l, w (i + 1, (r : ZMod n)) (i + 1, ((r + 1 : ℕ) : ZMod n))) -
      (∑ r ∈ Finset.range l, w (i, (r : ZMod n)) (i, ((r + 1 : ℕ) : ZMod n))) =
      w (i, (l : ZMod n)) (i + 1, (l : ZMod n)) - w (i, 0) (i + 1, 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcurl := hflat i (l : ZMod n)
    unfold plaquetteCurl at hcurl
    have htop :
        w (i + 1, (l : ZMod n) + 1) (i, (l : ZMod n) + 1) =
          -w (i, (l : ZMod n) + 1) (i + 1, (l : ZMod n) + 1) :=
      hskew (i, (l : ZMod n) + 1) (i + 1, (l : ZMod n) + 1) (Or.inl ⟨Or.inl rfl, rfl⟩)
    have hleft :
        w (i, (l : ZMod n) + 1) (i, (l : ZMod n)) =
          -w (i, (l : ZMod n)) (i, (l : ZMod n) + 1) :=
      hskew (i, (l : ZMod n)) (i, (l : ZMod n) + 1) (Or.inr ⟨rfl, Or.inl rfl⟩)
    have hcast : ((l + 1 : ℕ) : ZMod n) = (l : ZMod n) + 1 := by push_cast; rfl
    rw [hcast]
    linarith

/-- Homology invariance of vertical periods for flat 1-cochains on `T_{m,n}`: every column
carries the same vertical period as column `0`. -/
theorem flat_vertPeriod_const {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ}
    (hskew : ∀ u v, (torusGraph m n hm hn).Adj u v → w v u = -w u v)
    (hflat : ∀ i j, plaquetteCurl m n w i j = 0)
    (i : ZMod m) :
    vertPeriod m n w i = vertPeriod m n w 0 := by
  have : NeZero m := ⟨by omega⟩
  have hstep : ∀ x : ZMod m, vertPeriod m n w (x + 1) = vertPeriod m n w x := by
    intro x
    have htel := flat_vertical_strip_telescope hm hn hskew hflat x n
    rw [ZMod.natCast_self, sub_self] at htel
    unfold vertPeriod
    linarith
  have hnat : ∀ k : ℕ, vertPeriod m n w (k : ZMod m) = vertPeriod m n w 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hstep, ih]
  rw [← ZMod.natCast_zmod_val i]
  exact hnat i.val

/-- Explicit harmonic potential on `T_{m,n}`: integrate the demeaned horizontal form along
row `0` and the demeaned vertical form along column `p.1`. -/
noncomputable def torusHarmonicPotential (m n : ℕ)
    (w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ) (p : ZMod m × ZMod n) : ℝ :=
  cycleHarmonicPotential m (fun x y => w (x, 0) (y, 0)) p.1 +
    cycleHarmonicPotential n (fun x y => w (p.1, x) (p.1, y)) p.2

/-- **Exact two-sided discrete Hodge `L∞` optimality on the 2D torus `T_{m,n}` (`m, n ≥ 3`):**
a flat (zero-plaquette-curl) skew-symmetric 1-cochain `w` on `T_{m,n}` admits a potential
`f` within `L∞` distance `ε` on every edge **if and only if**
`max (|horizPeriod w 0| / m) (|vertPeriod w 0| / n) ≤ ε`.
Both sides are witnessed explicitly: the two homology generators give the lower bound, and
`torusHarmonicPotential` attains equality on every horizontal and vertical edge. -/
theorem torus_flat_coboundary_approx_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ}
    (hskew : ∀ u v, (torusGraph m n hm hn).Adj u v → w v u = -w u v)
    (hflat : ∀ i j, plaquetteCurl m n w i j = 0) (ε : ℝ) :
    (∃ f : ZMod m × ZMod n → ℝ,
      ∀ u v, (torusGraph m n hm hn).Adj u v → |w u v - (f v - f u)| ≤ ε) ↔
      max (|horizPeriod m n w 0| / (m : ℝ)) (|vertPeriod m n w 0| / (n : ℝ)) ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨f, hf⟩
    have hh := holonomy_mean_lower_bound hf (horizWalk m n hm hn 0)
      (by rw [horizWalk_length]; omega)
    have hv := holonomy_mean_lower_bound hf (vertWalk m n hm hn 0)
      (by rw [vertWalk_length]; omega)
    rw [integral_horizWalk, horizWalk_length] at hh
    rw [integral_vertWalk, vertWalk_length] at hv
    exact max_le hh hv
  · intro hε
    have hε₁ : |horizPeriod m n w 0| / (m : ℝ) ≤ ε := (le_max_left _ _).trans hε
    have hε₂ : |vertPeriod m n w 0| / (n : ℝ) ≤ ε := (le_max_right _ _).trans hε
    refine ⟨torusHarmonicPotential m n w, ?_⟩
    have hhoriz_fwd : ∀ (i : ZMod m) (j : ZMod n),
        w (i, j) (i + 1, j) -
            (torusHarmonicPotential m n w (i + 1, j) - torusHarmonicPotential m n w (i, j)) =
          horizPeriod m n w 0 / (m : ℝ) := by
      intro i j
      have hrow0 := cycleHarmonicPotential_step hm (fun x y => w (x, 0) (y, 0)) i
      have hper0 : cyclePeriod m (fun x y => w (x, 0) (y, 0)) = horizPeriod m n w 0 := rfl
      rw [hper0] at hrow0
      have hvp1 : cyclePeriod n (fun x y => w (i + 1, x) (i + 1, y)) = vertPeriod m n w 0 := by
        change vertPeriod m n w (i + 1) = vertPeriod m n w 0
        exact flat_vertPeriod_const hm hn hskew hflat (i + 1)
      have hvp0 : cyclePeriod n (fun x y => w (i, x) (i, y)) = vertPeriod m n w 0 := by
        change vertPeriod m n w i = vertPeriod m n w 0
        exact flat_vertPeriod_const hm hn hskew hflat i
      have hcol_diff :
          cycleHarmonicPotential n (fun x y => w (i + 1, x) (i + 1, y)) j -
              cycleHarmonicPotential n (fun x y => w (i, x) (i, y)) j =
            w (i, j) (i + 1, j) - w (i, 0) (i + 1, 0) := by
        unfold cycleHarmonicPotential
        rw [hvp1, hvp0, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have htel := flat_vertical_strip_telescope hm hn hskew hflat i j.val
        rw [ZMod.natCast_zmod_val j] at htel
        linarith
      unfold torusHarmonicPotential
      dsimp only
      linarith
    have hvert_fwd : ∀ (i : ZMod m) (j : ZMod n),
        w (i, j) (i, j + 1) -
            (torusHarmonicPotential m n w (i, j + 1) - torusHarmonicPotential m n w (i, j)) =
          vertPeriod m n w 0 / (n : ℝ) := by
      intro i j
      have hcol := cycleHarmonicPotential_step hn (fun x y => w (i, x) (i, y)) j
      have hvp : cyclePeriod n (fun x y => w (i, x) (i, y)) = vertPeriod m n w 0 := by
        change vertPeriod m n w i = vertPeriod m n w 0
        exact flat_vertPeriod_const hm hn hskew hflat i
      rw [hvp] at hcol
      unfold torusHarmonicPotential
      dsimp only
      linarith
    rintro ⟨i, j⟩ ⟨i', j'⟩ huv
    rcases huv with ⟨h1, hj⟩ | ⟨hi, h2⟩
    · dsimp only at h1 hj
      subst hj
      rcases h1 with rfl | rfl
      · rw [hhoriz_fwd i j, abs_div, abs_of_pos hm_pos]
        exact hε₁
      · have hrev : w (i' + 1, j) (i', j) = -w (i', j) (i' + 1, j) :=
          hskew (i', j) (i' + 1, j) (Or.inl ⟨Or.inl rfl, rfl⟩)
        have hstep := hhoriz_fwd i' j
        have hneg :
            w (i' + 1, j) (i', j) -
                (torusHarmonicPotential m n w (i', j) -
                  torusHarmonicPotential m n w (i' + 1, j)) =
              -(horizPeriod m n w 0 / (m : ℝ)) := by
          rw [hrev]
          linarith
        rw [hneg, abs_neg, abs_div, abs_of_pos hm_pos]
        exact hε₁
    · dsimp only at hi h2
      subst hi
      rcases h2 with rfl | rfl
      · rw [hvert_fwd i j, abs_div, abs_of_pos hn_pos]
        exact hε₂
      · have hrev : w (i, j' + 1) (i, j') = -w (i, j') (i, j' + 1) :=
          hskew (i, j') (i, j' + 1) (Or.inr ⟨rfl, Or.inl rfl⟩)
        have hstep := hvert_fwd i j'
        have hneg :
            w (i, j' + 1) (i, j') -
                (torusHarmonicPotential m n w (i, j') -
                  torusHarmonicPotential m n w (i, j' + 1)) =
              -(vertPeriod m n w 0 / (n : ℝ)) := by
          rw [hrev]
          linarith
        rw [hneg, abs_neg, abs_div, abs_of_pos hn_pos]
        exact hε₂

/-- Exact gluing criterion on the 2D discrete torus `T_{m,n}`: a flat skew-symmetric
1-cochain is exact iff both fundamental homology periods vanish (`H¹(T²; ℝ) ≅ ℝ²`). -/
theorem torus_flat_exact_iff_periods_zero {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : (ZMod m × ZMod n) → (ZMod m × ZMod n) → ℝ}
    (hskew : ∀ u v, (torusGraph m n hm hn).Adj u v → w v u = -w u v)
    (hflat : ∀ i j, plaquetteCurl m n w i j = 0) :
    (∃ f : ZMod m × ZMod n → ℝ,
      ∀ u v, (torusGraph m n hm hn).Adj u v → w u v = f v - f u) ↔
      horizPeriod m n w 0 = 0 ∧ vertPeriod m n w 0 = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h0 := torus_flat_coboundary_approx_iff hm hn hskew hflat 0
  constructor
  · rintro ⟨f, hf⟩
    have hmax :
        max (|horizPeriod m n w 0| / (m : ℝ)) (|vertPeriod m n w 0| / (n : ℝ)) ≤ 0 :=
      h0.mp ⟨f, fun u v huv => by rw [hf u v huv, sub_self, abs_zero]⟩
    have h1le : |horizPeriod m n w 0| / (m : ℝ) ≤ 0 := (le_max_left _ _).trans hmax
    have h2le : |vertPeriod m n w 0| / (n : ℝ) ≤ 0 := (le_max_right _ _).trans hmax
    have h1eq : |horizPeriod m n w 0| / (m : ℝ) = 0 :=
      le_antisymm h1le (div_nonneg (abs_nonneg _) (le_of_lt hm_pos))
    have h2eq : |vertPeriod m n w 0| / (n : ℝ) = 0 :=
      le_antisymm h2le (div_nonneg (abs_nonneg _) (le_of_lt hn_pos))
    exact ⟨abs_eq_zero.mp ((div_eq_zero_iff.mp h1eq).resolve_right (ne_of_gt hm_pos)),
      abs_eq_zero.mp ((div_eq_zero_iff.mp h2eq).resolve_right (ne_of_gt hn_pos))⟩
  · rintro ⟨h1, h2⟩
    have hle :
        max (|horizPeriod m n w 0| / (m : ℝ)) (|vertPeriod m n w 0| / (n : ℝ)) ≤ 0 := by
      simp [h1, h2]
    obtain ⟨f, hf⟩ := h0.mpr hle
    exact ⟨f, fun u v huv => sub_eq_zero.mp (abs_nonpos_iff.mp (hf u v huv))⟩

/-- Constant-flux harmonic 1-form on `T_{m,n}` with horizontal flux `α` and vertical flux `β`. -/
def torusHarmonicForm (m n : ℕ) (α β : ℝ) (p q : ZMod m × ZMod n) : ℝ :=
  if p.2 = q.2 then cycleUniformForm m α p.1 q.1
  else if p.1 = q.1 then cycleUniformForm n β p.2 q.2
  else 0

theorem torusHarmonicForm_skew {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (α β : ℝ) :
    ∀ u v, (torusGraph m n hm hn).Adj u v →
      torusHarmonicForm m n α β v u = -torusHarmonicForm m n α β u v := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ huv
  rcases huv with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
  · simp only [torusHarmonicForm, ↓reduceIte]
    exact cycleUniformForm_skew hm α i i' h1
  · have hne : j ≠ j' := (cycleGraph n hn).ne_of_adj h2
    simp only [torusHarmonicForm, hne, hne.symm, ↓reduceIte]
    exact cycleUniformForm_skew hn β j j' h2

theorem torusHarmonicForm_flat {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (α β : ℝ)
    (i : ZMod m) (j : ZMod n) :
    plaquetteCurl m n (torusHarmonicForm m n α β) i j = 0 := by
  have hn1 : j + 1 ≠ j := zmod_add_one_ne_self hn j
  have hm2 : i ≠ i + 1 + 1 := by
    intro hx
    have h1 : (1 : ZMod m) = -1 := by
      have h0 : (1 : ZMod m) + 1 = 0 := by
        have := congrArg (fun z => z - i) hx
        simpa [add_assoc] using this.symm
      exact eq_neg_of_add_eq_zero_left h0
    exact zmod_one_ne_neg_one hm h1
  have hn2 : j ≠ j + 1 + 1 := by
    intro hx
    have h1 : (1 : ZMod n) = -1 := by
      have h0 : (1 : ZMod n) + 1 = 0 := by
        have := congrArg (fun z => z - j) hx
        simpa [add_assoc] using this.symm
      exact eq_neg_of_add_eq_zero_left h0
    exact zmod_one_ne_neg_one hn h1
  unfold plaquetteCurl torusHarmonicForm cycleUniformForm
  simp [hn1, hn1.symm, hm2, hn2]

/-- **Extremal harmonic witness on `T_{m,n}`:** for arbitrary prescribed fluxes `α, β : ℝ`,
`torusHarmonicForm m n α β` is flat, carries horizontal period `m * α` and vertical period
`n * β`, and pins the exact two-sided `L∞` coboundary distance at `max |α| |β|`. -/
theorem torusHarmonicForm_sharp {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (α β : ℝ) :
    horizPeriod m n (torusHarmonicForm m n α β) 0 = (m : ℝ) * α ∧
      vertPeriod m n (torusHarmonicForm m n α β) 0 = (n : ℝ) * β ∧
      (∀ ε : ℝ,
        (∃ f : ZMod m × ZMod n → ℝ,
          ∀ u v, (torusGraph m n hm hn).Adj u v →
            |torusHarmonicForm m n α β u v - (f v - f u)| ≤ ε) ↔ max |α| |β| ≤ ε) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hh : horizPeriod m n (torusHarmonicForm m n α β) 0 = (m : ℝ) * α := by
    unfold horizPeriod torusHarmonicForm cycleUniformForm
    have hterm : ∀ k : ℕ, (((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1) := by
      intro k; push_cast; rfl
    simp [hterm]
  have hv : vertPeriod m n (torusHarmonicForm m n α β) 0 = (n : ℝ) * β := by
    unfold vertPeriod torusHarmonicForm cycleUniformForm
    have hterm : ∀ l : ℕ, (((l + 1 : ℕ) : ZMod n) = (l : ZMod n) + 1) := by
      intro l; push_cast; rfl
    simp [hterm, hn1]
  refine ⟨hh, hv, fun ε => ?_⟩
  rw [torus_flat_coboundary_approx_iff hm hn (torusHarmonicForm_skew hm hn α β)
    (torusHarmonicForm_flat hm hn α β) ε, hh, hv, abs_mul, abs_mul,
    abs_of_pos hm_pos, abs_of_pos hn_pos,
    mul_div_cancel_left₀ _ (ne_of_gt hm_pos),
    mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]

/-- Single-plaquette vortex 1-cochain on `T_{m,n}` supported on the 4 directed edges of the
`(0, 0)` plaquette with value `+1` (and `-1` on their reverses). -/
def plaquetteVortex (m n : ℕ) (p q : ZMod m × ZMod n) : ℝ :=
  if (p = (0, 0) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (1, 1)) ∨
      (p = (1, 1) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (0, 0)) then 1
  else if (p = (1, 0) ∧ q = (0, 0)) ∨ (p = (1, 1) ∧ q = (1, 0)) ∨
      (p = (0, 1) ∧ q = (1, 1)) ∨ (p = (0, 0) ∧ q = (0, 1)) then -1
  else 0

/-- **Extremal non-flat curvature witness on `T_{m,n}` (`m, n ≥ 3`):**
`plaquetteVortex m n` has `plaquetteCurl = 4` at `(0, 0)` and edge norm `≤ 1`, pinning the
exact two-sided `L∞` coboundary distance at `1 = |plaquetteCurl| / 4` (attained by `f = 0`),
while its horizontal loop average `|horizPeriod 0| / m = 1 / m < 1` strictly underestimates
the true gluing obstruction by a factor of `m`. -/
theorem plaquetteVortex_sharp {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    plaquetteCurl m n (plaquetteVortex m n) 0 0 = 4 ∧
      horizPeriod m n (plaquetteVortex m n) 0 = 1 ∧
      |horizPeriod m n (plaquetteVortex m n) 0| / (m : ℝ) < 1 ∧
      (∀ ε : ℝ,
        (∃ f : ZMod m × ZMod n → ℝ,
          ∀ u v, (torusGraph m n hm hn).Adj u v →
            |plaquetteVortex m n u v - (f v - f u)| ≤ ε) ↔ 1 ≤ ε) := by
  have hm1 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm
  have hn1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcurl : plaquetteCurl m n (plaquetteVortex m n) 0 0 = 4 := by
    unfold plaquetteCurl plaquetteVortex
    simp only [zero_add]
    norm_num
  have hhoriz : horizPeriod m n (plaquetteVortex m n) 0 = 1 := by
    unfold horizPeriod
    have hrange : Finset.range m = Finset.range (1 + (m - 1)) := by
      congr 1
      omega
    rw [hrange, Finset.sum_range_add]
    have hfirst :
        (∑ k ∈ Finset.range 1,
          plaquetteVortex m n ((k : ZMod m), 0) (((k + 1 : ℕ) : ZMod m), 0)) = 1 := by
      simp [plaquetteVortex]
    have hrest :
        (∑ k ∈ Finset.range (m - 1),
          plaquetteVortex m n (((1 + k : ℕ) : ZMod m), 0)
            (((1 + k + 1 : ℕ) : ZMod m), 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk_lt : k < m - 1 := Finset.mem_range.mp hk
      have hne0 : ((1 + k : ℕ) : ZMod m) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hnot_rev : ¬ (((1 + k : ℕ) : ZMod m) = 1 ∧ ((1 + k + 1 : ℕ) : ZMod m) = 0) := by
        rintro ⟨h1, h2⟩
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
        have hk0 : k = 0 := by omega
        subst hk0
        have hv2 := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv2
        omega
      have hne0' : (1 : ZMod m) + (k : ZMod m) ≠ 0 := by simpa using hne0
      have hnot_rev' :
          ¬ ((1 : ZMod m) + (k : ZMod m) = 1 ∧ (1 : ZMod m) + (k : ZMod m) + 1 = 0) := by
        simpa [add_assoc] using hnot_rev
      unfold plaquetteVortex
      simp only [Nat.cast_add, Nat.cast_one, Prod.mk.injEq, hne0', false_and, hn1.symm,
        and_false, or_false, ↓reduceIte, and_true]
      split_ifs with h
      · exact absurd h hnot_rev'
      · rfl
    rw [hfirst, hrest, add_zero]
  have hlt : |horizPeriod m n (plaquetteVortex m n) 0| / (m : ℝ) < 1 := by
    rw [hhoriz, abs_one, div_lt_one hm_pos]
    exact_mod_cast (show 1 < m by omega)
  refine ⟨hcurl, hhoriz, hlt, fun ε => ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    have hlow := plaquette_lower_bound hm hn hf 0 0
    rw [hcurl] at hlow
    norm_num at hlow
    exact hlow
  · intro hε
    refine ⟨fun _ => 0, fun u v _ => ?_⟩
    simp only [sub_self, sub_zero]
    unfold plaquetteVortex
    split_ifs <;> norm_num <;> linarith

end TorusSharpness

end StacksFrontier.ChartPeriods

#print axioms StacksFrontier.ChartPeriods.integral_append
#print axioms StacksFrontier.ChartPeriods.integral_difference
#print axioms StacksFrontier.ChartPeriods.exact_iff_comparison
#print axioms StacksFrontier.ChartPeriods.exact_iff_closed_periods
#print axioms StacksFrontier.ChartPeriods.primitive_offset
#print axioms StacksFrontier.ChartPeriods.integral_copy
#print axioms StacksFrontier.ChartPeriods.exact_imp_skew
#print axioms StacksFrontier.ChartPeriods.integral_reverse
#print axioms StacksFrontier.ChartPeriods.integral_add_coboundary_closed
#print axioms StacksFrontier.ChartPeriods.integral_eq_tree_add_residualSum
#print axioms StacksFrontier.ChartPeriods.abs_walkResidualSum_le_mul_chordCount
#print axioms StacksFrontier.ChartPeriods.holonomy_lower_bound
#print axioms StacksFrontier.ChartPeriods.holonomy_mean_lower_bound
#print axioms StacksFrontier.ChartPeriods.non_skew_lower_bound
#print axioms StacksFrontier.ChartPeriods.cycle_coboundary_approx_iff
#print axioms StacksFrontier.ChartPeriods.cycle_exact_iff_period_zero
#print axioms StacksFrontier.ChartPeriods.cycleUniformForm_sharp
#print axioms StacksFrontier.ChartPeriods.plaquette_lower_bound
#print axioms StacksFrontier.ChartPeriods.torus_flat_coboundary_approx_iff
#print axioms StacksFrontier.ChartPeriods.torus_flat_exact_iff_periods_zero
#print axioms StacksFrontier.ChartPeriods.torusHarmonicForm_sharp
#print axioms StacksFrontier.ChartPeriods.plaquetteVortex_sharp

