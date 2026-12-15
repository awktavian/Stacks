module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Transporter fibers of a group action

The arrows from `x` to `y` in the action groupoid are the elements carrying
`x` to `y`. A chosen arrow identifies this fiber with the source stabilizer,
not with a point of the orbit quotient. The cardinality consequence does not
depend on the choice. This is a statement about pointwise group actions, not
effectivity of descent for a stack over a site.
-/

@[expose] public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- Arrows of the pointwise action groupoid. -/
def Transporter (x y : X) := {g : G // g • x = y}

/-- Right multiplication by the source stabilizer parametrizes a transporter
once an arrow is chosen. This is a bijection even for infinite groups. -/
def transporterEquivStabilizer {x y : X} (a : Transporter (G := G) x y) :
    stabilizer G x ≃ Transporter (G := G) x y where
  toFun s := ⟨a.val * s.val, by rw [mul_smul, s.property]; exact a.property⟩
  invFun b := ⟨a.val⁻¹ * b.val, by
    rw [mem_stabilizer_iff, mul_smul, b.property]
    exact (inv_smul_eq_iff).2 a.property.symm⟩
  left_inv s := by apply Subtype.ext; exact inv_mul_cancel_left _ _
  right_inv b := by apply Subtype.ext; exact mul_inv_cancel_left _ _

/-- The size of a nonempty arrow fiber is exactly the size of the stabilizer. -/
theorem card_transporter_eq_stabilizer {x y : X} (a : Transporter (G := G) x y)
    [Fintype (Transporter (G := G) x y)] [Fintype (stabilizer G x)] :
    Fintype.card (Transporter (G := G) x y) = Fintype.card (stabilizer G x) :=
  (Fintype.card_congr (transporterEquivStabilizer a)).symm

/-- Moving the source to the target transports the stabilizer by conjugation.
This is the isomorphism along which any finite-group invariants must be moved. -/
def transporterStabilizerMulEquiv {x y : X} (a : Transporter (G := G) x y) :
    stabilizer G x ≃* stabilizer G y where
  toFun s := ⟨a.val * s.val * a.val⁻¹, by
    have ha : a.val⁻¹ • y = x := (inv_smul_eq_iff).2 a.property.symm
    rw [mem_stabilizer_iff, mul_smul, ha, mul_smul, s.property]
    exact a.property⟩
  invFun t := ⟨a.val⁻¹ * t.val * a.val, by
    rw [mem_stabilizer_iff, mul_smul, a.property, mul_smul, t.property]
    exact (inv_smul_eq_iff).2 a.property.symm⟩
  left_inv s := by apply Subtype.ext; change a.val⁻¹ * (a.val * s.val * a.val⁻¹) * a.val = s.val
                   simp [mul_assoc]
  right_inv t := by apply Subtype.ext; change a.val * (a.val⁻¹ * t.val * a.val) * a.val⁻¹ = t.val
                    simp [← mul_assoc]
  map_mul' s t := by
    apply Subtype.ext
    change a.val * (s.val * t.val) * a.val⁻¹ =
      (a.val * s.val * a.val⁻¹) * (a.val * t.val * a.val⁻¹)
    simp [mul_assoc]

/-- Loop arrows at an element under conjugation are its group centralizer. -/
def conjugationTransporterEquivCentralizer (g : G) :
    Transporter (G := ConjAct G) g g ≃ (Subgroup.centralizer {g} : Subgroup G) :=
  { toFun := fun a => ⟨ConjAct.ofConjAct a.val, by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h := a.property
      rw [ConjAct.smul_eq_mulAut_conj] at h
      change ConjAct.ofConjAct a.val * g * (ConjAct.ofConjAct a.val)⁻¹ = g at h
      exact mul_inv_eq_iff_eq_mul.mp h⟩
    invFun := fun s => ⟨ConjAct.toConjAct s.val, by
      rw [ConjAct.toConjAct_smul_eq_mulAut_conj]
      change s.val * g * s.val⁻¹ = g
      exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp s.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end MulAction

#print axioms MulAction.transporterEquivStabilizer
#print axioms MulAction.card_transporter_eq_stabilizer
#print axioms MulAction.transporterStabilizerMulEquiv
#print axioms MulAction.conjugationTransporterEquivCentralizer
