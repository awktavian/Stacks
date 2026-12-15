module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

public section

namespace StacksFrontier.FiniteCounting

/-- Distinct prime count. The positive arithmetic domain excludes zero. -/
def omegaDistinct (n : ℕ) : ℕ := n.primeFactors.card

/-- Total number of prime factors, with multiplicity. -/
def omegaTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p

theorem omegaDistinct_pow (n k : ℕ) (hk : k ≠ 0) :
    omegaDistinct (n ^ k) = omegaDistinct n := by
  simp [omegaDistinct, Nat.primeFactors_pow n hk]

theorem omegaTotal_pow (n k : ℕ) (hk : k ≠ 0) :
    omegaTotal (n ^ k) = k * omegaTotal n := by
  simp [omegaTotal, Nat.primeFactors_pow n hk, Nat.factorization_pow, Finset.mul_sum]

theorem positive_power_preserves_radical (n k : ℕ) (hk : k ≠ 0) :
    UniqueFactorizationMonoid.radical (n ^ k) = UniqueFactorizationMonoid.radical n := by
  simp [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow n hk]

/-- A common exponent on every prime fiber is precisely reconstructed by raising
the support radical to that exponent. -/
theorem uniform_exponents_rebuild (n k : ℕ) (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, n.factorization p = k) :
    n = UniqueFactorizationMonoid.radical n ^ k := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  exact (Nat.prod_primeFactors_pow_factorization hn).trans
    (Finset.prod_congr rfl fun p hp => by rw [h p hp])

#print axioms omegaDistinct_pow
#print axioms omegaTotal_pow
#print axioms positive_power_preserves_radical
#print axioms uniform_exponents_rebuild

end StacksFrontier.FiniteCounting
