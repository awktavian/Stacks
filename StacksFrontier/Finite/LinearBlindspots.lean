import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! Exact and stable finite blind-spot design. A record glues by agreeing on
shared coordinates; a decoder is only a recovery guarantee for its declared
target. These are linear/amplitude records, not thermal histograms. -/
namespace StacksFrontier.Finite.LinearBlindspots
open scoped BigOperators

section Linear
variable {K X Y Z W : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]

theorem joined_kernel (O : X →ₗ[K] Y) (S : X →ₗ[K] Z) :
    (O.prod S).ker = O.ker ⊓ S.ker := LinearMap.ker_prod O S

/-- Decoder on the exact realizable image; no arbitrary extension to the
ambient observation space is needed. -/
theorem target_factors_on_range_iff (O : X →ₗ[K] Y) (T : X →ₗ[K] W) :
    (∃ D : LinearMap.range O →ₗ[K] W, ∀ x, D (O.rangeRestrict x) = T x) ↔
      O.ker ≤ T.ker := by
  constructor
  · rintro ⟨D, hD⟩ x hx
    have hzero : O.rangeRestrict x = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (by rw [← hD, hzero, map_zero])
  · intro h
    let D := ((LinearMap.ker O).liftQ T h).comp O.quotKerEquivRange.symm.toLinearMap
    refine ⟨D, fun x => ?_⟩
    change (O.ker.liftQ T h) (O.quotKerEquivRange.symm (O.rangeRestrict x)) = T x
    have he : O.quotKerEquivRange.symm (O.rangeRestrict x) = O.ker.mkQ x :=
      O.quotKerEquivRange_symm_apply_image x (LinearMap.mem_range_self O x)
    rw [he]
    rfl

theorem joined_target_factors_iff (O : X →ₗ[K] Y) (S : X →ₗ[K] Z) (T : X →ₗ[K] W) :
    (∃ D : LinearMap.range (O.prod S) →ₗ[K] W, ∀ x, D ((O.prod S).rangeRestrict x) = T x) ↔
      O.ker ⊓ S.ker ≤ T.ker := by
  rw [target_factors_on_range_iff, joined_kernel]
end Linear

section Coordinates
variable {ι : Type*} [DecidableEq ι]

def mask (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ := if i ∈ s then x i else 0

/-- Sufficient decoder for exact compatible observations. When both sensors
measure the same coordinate, choose the first consistently. -/
def decode (s t : Finset ι) (obs : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ :=
  if i ∈ t then if i ∈ s then obs.1 i else obs.2 i else 0

theorem decode_of_subset (s u t : Finset ι) (h : t ⊆ s ∪ u) (x : ι → ℝ) :
    decode s t (mask s x, mask u x) = mask t x := by
  funext i
  by_cases ht : i ∈ t
  · have hu := Finset.mem_union.mp (h ht)
    rcases hu with hs | hu
    · simp [decode, mask, ht, hs]
    · by_cases hs : i ∈ s <;> simp [decode, mask, ht, hs, hu]
  · simp [decode, mask, ht]

theorem exact_mask_recovery_iff (s u t : Finset ι) :
    (∃ D : ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ),
      ∀ x, D (mask s x, mask u x) = mask t x) ↔ t ⊆ s ∪ u := by
  constructor
  · rintro ⟨D, hD⟩ i ht
    by_contra hnot
    have hs : i ∉ s := fun h => hnot (Finset.mem_union_left _ h)
    have hu : i ∉ u := fun h => hnot (Finset.mem_union_right _ h)
    let x : ι → ℝ := fun j => if j = i then 1 else 0
    let z : ι → ℝ := fun _ => 0
    have hh (a : Finset ι) (ha : i ∉ a) : mask a x = mask a z := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [mask, ha]
      · simp [mask, x, z, hji]
    have e := hD x
    rw [hh s hs, hh u hu, hD z] at e
    have ep := congrFun e i
    norm_num [mask, ht, x, z] at ep
  · intro h
    exact ⟨decode s t, decode_of_subset s u t h⟩

/-- Two consecutive coordinate filters keep just their intersection. -/
theorem mask_comp (s u : Finset ι) (x : ι → ℝ) :
    mask u (mask s x) = mask (s ∩ u) x := by
  funext i
  by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;>
    simp only [mask, Finset.mem_inter, hs, hu, true_and, false_and, and_false, ite_true, ite_false]

/-- The support still visible after each successive stage signs off. -/
def survivingMask (seed : Finset ι) (stages : List (Finset ι)) : Finset ι :=
  stages.foldl (fun support stage => support ∩ stage) seed

/-- Apply the initial mask, then apply each stage to the previous readout,
rather than re-reading erased coordinates from the original signal. -/
def serialMask (seed : Finset ι) (stages : List (Finset ι)) (x : ι → ℝ) : ι → ℝ :=
  stages.foldl (fun readout stage => mask stage readout) (mask seed x)

/-- Compile a series of exact filters into a single mask. There is no
independence assumption or re-sampling at an intermediate layer. -/
theorem serialMask_eq (seed : Finset ι) (stages : List (Finset ι)) (x : ι → ℝ) :
    serialMask seed stages x = mask (survivingMask seed stages) x := by
  induction stages generalizing seed with
  | nil => rfl
  | cons u stages ih =>
    change stages.foldl (fun readout stage => mask stage readout) (mask u (mask seed x)) =
      mask (survivingMask (seed ∩ u) stages) x
    rw [mask_comp]
    exact ih (seed ∩ u)

/-- Two serial pipelines fed by the same signal can be decoded jointly
exactly when the target is covered by their surviving supports. Stages in
series intersect; branches with separately retained readouts cover by union. -/
theorem parallel_serial_mask_recovery_iff (s u t : Finset ι)
    (left right : List (Finset ι)) :
    (∃ D : ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ),
        ∀ x, D (serialMask s left x, serialMask u right x) = mask t x) ↔
      t ⊆ survivingMask s left ∪ survivingMask u right := by
  simp only [serialMask_eq]
  exact exact_mask_recovery_iff (survivingMask s left) (survivingMask u right) t

/-- Perturbations are never amplified in any individual recovered coordinate;
this is an l-infinity statement, not a calibration of analog sensors. -/
theorem decode_coordinate_lipschitz (s t : Finset ι) (a b : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    |decode s t a i - decode s t b i| ≤ max |a.1 i - b.1 i| |a.2 i - b.2 i| := by
  by_cases ht : i ∈ t
  · by_cases hs : i ∈ s
    · simp [decode, ht, hs]
    · simp [decode, ht, hs]
  · simp [decode, ht, le_max_iff]

theorem decode_coordinate_lipschitz_attained (s t : Finset ι) (i : ι) (hi : i ∈ t) :
    |decode s t (fun _ => 1, fun _ => 1) i - decode s t (fun _ => 0, fun _ => 0) i| = 1 := by
  by_cases hs : i ∈ s <;> simp [decode, hi, hs]

/-- Exact minimum additional channel set for an immutable old mask. -/
theorem feasible_addition_iff (seen target added : Finset ι) :
    target ⊆ seen ∪ added ↔ target \ seen ⊆ added := by
  constructor
  · intro h i hi
    have h' := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (h h'.1)).resolve_left h'.2
  · intro h i hi
    by_cases hs : i ∈ seen
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hi,hs⟩))

theorem minimum_addition_feasible (seen target : Finset ι) :
    target ⊆ seen ∪ (target \ seen) :=
  (feasible_addition_iff seen target (target \ seen)).mpr Finset.Subset.rfl

theorem cheapest_addition (seen target added : Finset ι) (cost : ι → ℝ)
    (hn : ∀ i, 0 ≤ cost i) (h : target ⊆ seen ∪ added) :
    (∑ i ∈ target \ seen, cost i) ≤ ∑ i ∈ added, cost i :=
  Finset.sum_le_sum_of_subset_of_nonneg ((feasible_addition_iff seen target added).mp h)
    (fun i _ _ => hn i)

end Coordinates

#print axioms joined_kernel
#print axioms target_factors_on_range_iff
#print axioms joined_target_factors_iff
#print axioms decode_of_subset
#print axioms exact_mask_recovery_iff
#print axioms mask_comp
#print axioms serialMask_eq
#print axioms parallel_serial_mask_recovery_iff
#print axioms decode_coordinate_lipschitz
#print axioms decode_coordinate_lipschitz_attained
#print axioms minimum_addition_feasible
#print axioms feasible_addition_iff
#print axioms cheapest_addition
end StacksFrontier.Finite.LinearBlindspots
