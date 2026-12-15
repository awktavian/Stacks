module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

@[expose] public section

/-! A calibrated analogue score yields a digital filtered graph. The
vertex support travels with its edge mask: inactive isolated vertices must
not be counted as active components. Error interleaves filtrations, and
strict guard bands make the digital graph literally invariant. -/

namespace StacksFrontier.Finite.AnalogueDigitalTopology

def sublevel {X : Type*} (f : X → ℝ) (t : ℝ) : Set X :=
  {x | f x ≤ t}

theorem threshold_interleaving {X : Type*} (reference measured : X → ℝ) (t ε : ℝ)
    (h : ∀ x, |measured x - reference x| ≤ ε) :
    sublevel reference (t - ε) ⊆ sublevel measured t ∧
      sublevel measured t ⊆ sublevel reference (t + ε) := by
  constructor
  · intro x hx
    have hh := (abs_le.mp (h x)).2
    change reference x ≤ t - ε at hx
    change measured x ≤ t
    linarith
  · intro x hx
    have hh := (abs_le.mp (h x)).1
    change measured x ≤ t at hx
    change reference x ≤ t + ε
    linarith

theorem guarded_level_exact {X : Type*} (reference measured : X → ℝ) (t ε : ℝ)
    (h : ∀ x, |measured x - reference x| ≤ ε)
    (guard : ∀ x, ε < |reference x - t|) :
    sublevel measured t = sublevel reference t := by
  ext x
  change measured x ≤ t ↔ reference x ≤ t
  have hnoise := abs_le.mp (h x)
  have hg := guard x
  by_cases hx : reference x ≤ t
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hg
    have hy : measured x ≤ t := by linarith [hnoise.2]
    simp [hx, hy]
  · have hpos : 0 ≤ reference x - t := by linarith
    rw [abs_of_nonneg hpos] at hg
    have hy : ¬ measured x ≤ t := by linarith [hnoise.1]
    simp [hx, hy]

def maskedGraph {X : Type*} (G : SimpleGraph X) (S : Set X) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun {_ _} h => ⟨G.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x hx => G.loopless.irrefl x hx.1⟩

/-- Keep the support alongside the edges, so components of the inactive
ambient graph cannot masquerade as components of the digital output. -/
def digitalGraph {X : Type*} (G : SimpleGraph X) (f : X → ℝ) (t : ℝ) :
    Set X × SimpleGraph X :=
  let S := sublevel f t
  (S, maskedGraph G S)

theorem guarded_digital_graph_exact {X : Type*} (G : SimpleGraph X)
    (reference measured : X → ℝ) (t ε : ℝ)
    (h : ∀ x, |measured x - reference x| ≤ ε)
    (guard : ∀ x, ε < |reference x - t|) :
    digitalGraph G measured t = digitalGraph G reference t := by
  unfold digitalGraph
  rw [guarded_level_exact reference measured t ε h guard]

/-- Compatible discrete chart readings glue to exactly one global label,
without assuming a preferred chart or attempting to glue raw voltages. -/
theorem unique_label_glue {X I D : Type*} (cover : I → Set X) (chart : I → X → D)
    (covers : ∀ x, ∃ i, x ∈ cover i)
    (overlap : ∀ i j x, x ∈ cover i → x ∈ cover j → chart i x = chart j x) :
    ∃! label : X → D, ∀ i x, x ∈ cover i → label x = chart i x := by
  classical
  let label := fun x => chart (Classical.choose (covers x)) x
  have hlabel : ∀ i x, x ∈ cover i → label x = chart i x := by
    intro i x hi
    exact overlap _ _ _ (Classical.choose_spec (covers x)) hi
  refine ⟨label, hlabel, ?_⟩
  intro alt halt
  funext x
  obtain ⟨i, hi⟩ := covers x
  exact (halt i x hi).trans (hlabel i x hi).symm

/-- Hysteresis: a constant analogue level with error at most ε cannot produce
both a lower and an upper threshold crossing if their separation exceeds 2ε. -/
theorem no_noise_only_hysteresis_flip (level lo hi r s ε : ℝ)
    (hgap : 2 * ε < hi - lo) (hr : |r - level| ≤ ε) (hs : |s - level| ≤ ε) :
    ¬ (r ≤ lo ∧ hi ≤ s) := by
  rintro ⟨hlo, hhi⟩
  linarith [(abs_le.mp hr).1, (abs_le.mp hs).2]

/-- Lower sensing gain turns acquisition error and decoder residual into
a signal-space error. No inverse is assumed to exist off the model. -/
theorem reconstruction_error_of_gain {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (observe : X → Y) (γ εnoise εres : ℝ) (hγ : 0 < γ)
    (gain : ∀ x z, γ * dist x z ≤ dist (observe x) (observe z))
    (x z : X) (reading : Y)
    (hnoise : dist (observe x) reading ≤ εnoise)
    (hres : dist reading (observe z) ≤ εres) :
    dist x z ≤ (εnoise + εres) / γ := by
  apply (le_div_iff₀ hγ).mpr
  rw [mul_comm]
  exact (gain x z).trans ((dist_triangle _ reading _).trans (add_le_add hnoise hres))

/-- One reusable cross-stage assurance: model separation, acquisition error,
decoder residual and score gain imply exact equality of digital topology
whenever every reference score clears the resulting guard. -/
theorem guarded_graph_of_decoder {V X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : SimpleGraph V) (observe : X → Y) (score : X → ℝ)
    (L : NNReal) (γ εnoise εres threshold : ℝ) (hγ : 0 < γ)
    (gain : ∀ x z, γ * dist x z ≤ dist (observe x) (observe z))
    (hscore : LipschitzWith L score)
    (real decoded : V → X) (read : V → Y)
    (hnoise : ∀ i, dist (observe (real i)) (read i) ≤ εnoise)
    (hres : ∀ i, dist (read i) (observe (decoded i)) ≤ εres)
    (guard : ∀ i, (L : ℝ) * ((εnoise + εres) / γ) <
      |score (real i) - threshold|) :
    digitalGraph G (score ∘ decoded) threshold =
      digitalGraph G (score ∘ real) threshold := by
  apply guarded_digital_graph_exact G _ _ threshold ((L : ℝ) * ((εnoise + εres) / γ))
  · intro i
    change |score (decoded i) - score (real i)| ≤ _
    rw [← Real.dist_eq, dist_comm (score (decoded i)) (score (real i))]
    exact (hscore.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left
        (reconstruction_error_of_gain observe γ εnoise εres hγ gain
          (real i) (decoded i) (read i) (hnoise i) (hres i)) L.2)
  · exact guard

end StacksFrontier.Finite.AnalogueDigitalTopology

#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.threshold_interleaving
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.guarded_level_exact
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.guarded_digital_graph_exact
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.unique_label_glue
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.no_noise_only_hysteresis_flip
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.reconstruction_error_of_gain
#print axioms StacksFrontier.Finite.AnalogueDigitalTopology.guarded_graph_of_decoder
