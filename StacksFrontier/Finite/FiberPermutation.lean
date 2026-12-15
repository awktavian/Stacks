import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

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


/-- Stabilizer order for the unlabeled positions of a prime multiset. -/
def primeAut (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support, (n.factorization p).factorial

theorem primeAut_pos (n : ℕ) : 0 < primeAut n := by
  unfold primeAut
  exact Finset.prod_pos (fun p _ => Nat.factorial_pos _)

theorem primeAut_eq_one_iff (n : ℕ) (hn : n ≠ 0) : primeAut n = 1 ↔ Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn, primeAut,
    Finset.prod_eq_one_iff_of_one_le (fun p _ => Nat.factorial_pos (n.factorization p))]
  constructor
  · intro h p
    by_cases hp : p ∈ n.factorization.support
    · exact Nat.factorial_eq_one.mp (h p hp)
    · rw [Finsupp.notMem_support_iff.mp hp]
      exact Nat.zero_le _
  · intro h p _
    exact Nat.factorial_eq_one.mpr (h p)

theorem primeAut_ge_two (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) : 2 ≤ primeAut n := by
  have hp := primeAut_pos n
  have he : primeAut n ≠ 1 := fun h => hs ((primeAut_eq_one_iff n hn).mp h)
  omega

#print axioms primeAut_pos
#print axioms primeAut_eq_one_iff
#print axioms primeAut_ge_two


/-- The finite-groupoid mass attached to a single prime multiset. -/
def primeMass (n : ℕ) : ℚ := (primeAut n : ℚ)⁻¹

theorem primeMass_deweight (n : ℕ) : (primeAut n : ℚ) * primeMass n = 1 := by
  have hp : 0 < (primeAut n : ℚ) := by exact_mod_cast primeAut_pos n
  simp [primeMass, ne_of_gt hp]

theorem primeMass_nonsquarefree_le_half (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) :
    primeMass n ≤ (1 : ℚ) / 2 := by
  have hh : (2 : ℚ) ≤ (primeAut n : ℚ) := by exact_mod_cast primeAut_ge_two n hn hs
  simpa [primeMass, one_div] using (inv_anti₀ (show (0 : ℚ) < 2 by decide) hh)

theorem primeMass_finite_deweight (s : Finset ℕ) :
    ∑ n ∈ s, (primeAut n : ℚ) * primeMass n = (s.card : ℚ) := by
  simp [primeMass_deweight]

#print axioms primeMass_deweight
#print axioms primeMass_nonsquarefree_le_half
#print axioms primeMass_finite_deweight


theorem primeMass_squarefree_eq_one (n : ℕ) (hn : n ≠ 0) (hs : Squarefree n) :
    primeMass n = 1 := by
  simp [primeMass, (primeAut_eq_one_iff n hn).mpr hs]

theorem primeMass_ge_zero (n : ℕ) : 0 ≤ primeMass n := by
  exact inv_nonneg.mpr (by positivity)

theorem primeMass_half_sharp : primeMass 4 = (1 : ℚ) / 2 := by
  have hp : Nat.Prime 2 := by decide
  change primeMass (2 ^ 2) = (1 : ℚ) / 2
  unfold primeMass primeAut
  rw [hp.factorization_pow]
  change ((Finsupp.single 2 2).prod (fun _ a => Nat.factorial a) : ℕ) |> fun k => (k : ℚ)⁻¹ = (1 : ℚ) / 2
  rw [Finsupp.prod_single_index (by decide)]
  simp [Nat.factorial, one_div]

#print axioms primeMass_squarefree_eq_one
#print axioms primeMass_ge_zero
#print axioms primeMass_half_sharp

end StacksFrontier.FiniteCounting
