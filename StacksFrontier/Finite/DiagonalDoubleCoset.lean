module

public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

public section

namespace StacksFrontier.FiniteCounting

variable {G : Type*} [Group G]

/-- Equality in the left-coset carrier: representatives x and y give xH=yH. -/
def sameLeftCoset (H : Subgroup G) (x y : G) : Prop :=
  x⁻¹ * y ∈ H

/-- Two pairs of left cosets are related by the same left multiplication. -/
def diagonalCosetOrbit (H K : Subgroup G) (x y x' y' : G) : Prop :=
  ∃ u : G, sameLeftCoset H x' (u * x) ∧ sameLeftCoset K y' (u * y)

/-- After normalizing the first coset to H, two pairs are equivalent exactly
when the second coordinates are in the same H–K double coset. -/
theorem normalized_diagonal_iff_doubleCoset (H K : Subgroup G) (g g' : G) :
    diagonalCosetOrbit H K 1 g 1 g' ↔
      ∃ h ∈ H, ∃ k ∈ K, g' = h * g * k := by
  constructor
  · rintro ⟨u, hu, hg⟩
    unfold sameLeftCoset at hu hg
    simp only [inv_one, mul_one, one_mul] at hu
    refine ⟨u, hu, (g'⁻¹ * (u * g))⁻¹, K.inv_mem hg, ?_⟩
    group
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, ?_, ?_⟩
    · simpa [sameLeftCoset] using hh
    · unfold sameLeftCoset
      have he : (h * g * k)⁻¹ * (h * g) = k⁻¹ := by group
      rw [he]
      exact K.inv_mem hk

/-- Every pair can be put in normalized form (H, x⁻¹ y K). -/
theorem diagonalCoset_normalize (H K : Subgroup G) (x y : G) :
    diagonalCosetOrbit H K x y 1 (x⁻¹ * y) := by
  refine ⟨x⁻¹, ?_, ?_⟩ <;> simp [sameLeftCoset]

/-- The residual stabilizer of (H,gK) is H ∩ gKg⁻¹, expressed without
choosing coset representatives for members of K. -/
theorem normalized_pair_stabilizer (H K : Subgroup G) (g u : G) :
    (sameLeftCoset H 1 (u * 1) ∧ sameLeftCoset K g (u * g)) ↔
      u ∈ H ∧ ∃ k ∈ K, u = g * k * g⁻¹ := by
  simp only [sameLeftCoset, inv_one, mul_one, one_mul]
  constructor
  · rintro ⟨hh, hk⟩
    refine ⟨hh, g⁻¹ * (u * g), hk, ?_⟩
    group
  · rintro ⟨hh, k, hk, rfl⟩
    refine ⟨hh, ?_⟩
    have he : g⁻¹ * (g * k * g⁻¹ * g) = k := by group
    rw [he]
    exact hk

/-- Intrinsic comparison for arbitrary pairs, using relative representatives. -/
theorem diagonalCoset_iff_relative (H K : Subgroup G) (x y x' y' : G) :
    diagonalCosetOrbit H K x y x' y' ↔
      ∃ h ∈ H, ∃ k ∈ K, x'⁻¹ * y' = h * (x⁻¹ * y) * k := by
  constructor
  · rintro ⟨u, hu, hv⟩
    unfold sameLeftCoset at hu hv
    refine ⟨x'⁻¹ * (u * x), hu, (y'⁻¹ * (u * y))⁻¹, K.inv_mem hv, ?_⟩
    group
  · rintro ⟨h, hh, k, hk, he⟩
    refine ⟨x' * h * x⁻¹, ?_, ?_⟩
    · unfold sameLeftCoset
      have h1 : x'⁻¹ * (x' * h * x⁻¹ * x) = h := by group
      rw [h1]
      exact hh
    · unfold sameLeftCoset
      have hy' : y' = x' * (h * (x⁻¹ * y) * k) := by
        rw [← he]
        group
      rw [hy']
      have h2 : (x' * (h * (x⁻¹ * y) * k))⁻¹ * (x' * h * x⁻¹ * y) = k⁻¹ := by group
      rw [h2]
      exact K.inv_mem hk

#print axioms diagonalCoset_iff_relative
#print axioms normalized_diagonal_iff_doubleCoset
#print axioms diagonalCoset_normalize
#print axioms normalized_pair_stabilizer

end StacksFrontier.FiniteCounting
