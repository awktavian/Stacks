import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Defs

namespace StacksFrontier.FiniteCounting

variable {X P : Type*}

def Preserving (label : X → P) :=
  {s : Equiv.Perm X // ∀ x, label (s x) = label x}

/-- Restrict a label-preserving permutation to each label fiber. -/
def restrictFibers (label : X → P) (s : Preserving label) (p : P) :
    Equiv.Perm {x // label x = p} where
  toFun x := ⟨s.1 x.1, (s.2 x.1).trans x.2⟩
  invFun x := ⟨s.1.symm x.1, (by
    have h := s.2 (s.1.symm x.1)
    exact h.symm.trans ((congrArg label (s.1.apply_symm_apply x.1)).trans x.2))⟩
  left_inv x := Subtype.ext (s.1.symm_apply_apply x.1)
  right_inv x := Subtype.ext (s.1.apply_symm_apply x.1)

/-- Assemble independent permutations of the fibers. -/
def assembleFibers (label : X → P) (s : ∀ p, Equiv.Perm {x // label x = p}) :
    Preserving label := by
  let e : X ≃ (Σ p : P, {x // label x = p}) :=
    { toFun := fun x => ⟨label x, ⟨x, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨p, x, rfl⟩; rfl }
  exact ⟨(e.trans (Equiv.sigmaCongrRight s)).trans e.symm, fun x => (s (label x) ⟨x, rfl⟩).2⟩

/-- The automorphism carrier of a finite labeled object decomposes over fibers. -/
def preservingEquiv (label : X → P) :
    Preserving label ≃ (∀ p, Equiv.Perm {x // label x = p}) where
  toFun := restrictFibers label
  invFun := assembleFibers label
  left_inv s := by
    apply Subtype.ext
    ext x
    rfl
  right_inv s := by
    funext p
    ext ⟨x, hx⟩
    subst p
    rfl

theorem card_preserving [Finite X] [Fintype P] (label : X → P) :
    Nat.card (Preserving label) = ∏ p, (Nat.card {x // label x = p}).factorial := by
  rw [Nat.card_congr (preservingEquiv label), Nat.card_pi]
  exact Finset.prod_congr rfl (fun p _ => Nat.card_perm)

/-- Multiplicity of a prime in the prime-label list equals its factorization exponent. -/
theorem prime_multiplicity (n p : ℕ) :
    n.primeFactorsList.count p = n.factorization p := Nat.primeFactorsList_count_eq

#print axioms restrictFibers
#print axioms assembleFibers
#print axioms preservingEquiv
#print axioms card_preserving
#print axioms prime_multiplicity

end StacksFrontier.FiniteCounting
