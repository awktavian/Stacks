module

public import Mathlib.Algebra.Group.Defs

public section
namespace StacksFrontier.FiniteCounting

variable {A G : Type*} [Mul A]

/-- One labeled transition of the right multiplication graph. -/
def rightStep (s : A) : A → A := fun x => x * s

/-- A transition graph can be labeled without associativity. Collapsing every
two-step word to its algebra product is possible precisely when it is associative. -/
theorem rightStep_word_collapse_iff :
    (∀ a b : A, rightStep b ∘ rightStep a = rightStep (a * b)) ↔
      (∀ x a b : A, (x * a) * b = x * (a * b)) := by
  constructor
  · intro h x a b
    exact congrFun (h a b) x
  · intro h a b
    funext x
    exact h x a b

/-- No information-preserving multiplication encoding can send a genuinely
nonassociative product into an associative multiplication. -/
theorem associative_of_injective_mul_encoding [Semigroup G] (f : A → G)
    (hi : Function.Injective f) (hm : ∀ a b, f (a * b) = f a * f b) :
    ∀ a b c : A, (a * b) * c = a * (b * c) := by
  intro a b c
  apply hi
  simp only [hm, mul_assoc]

/-- Group right steps compose by multiplying their labels in the order taken. -/
theorem group_rightStep_collapse [Semigroup G] (a b : G) :
    rightStep b ∘ rightStep a = rightStep (a * b) :=
  rightStep_word_collapse_iff.mpr mul_assoc a b

#print axioms rightStep_word_collapse_iff
#print axioms associative_of_injective_mul_encoding
#print axioms group_rightStep_collapse

end StacksFrontier.FiniteCounting
