module

public import Mathlib.Data.Set.Basic

@[expose] public section

namespace StacksFrontier.Examples.PairedInvolutionScreen
open Set
variable {X : Type*}

/-- Reading each chosen point and its partner is complete exactly when that
two-chart screen covers the carrier. No coefficient or metric assumed. -/
theorem separates_iff_cover (τ : X → X) (S : Set X) :
    (∀ f g : X → Bool, (∀ x ∈ S, f x=g x ∧ f (τ x)=g (τ x)) → f=g) ↔
      S ∪ τ '' S = univ := by
  classical
  constructor
  · intro h
    apply eq_univ_of_forall
    intro x
    by_contra hx
    let f : X → Bool := fun y => decide (y=x)
    have hf : f = fun _ => false := h f (fun _ => false) (by
      intro y hy
      have hy' : y ≠ x := fun e => hx (e ▸ Or.inl hy)
      have ht' : τ y ≠ x := fun e => hx (e ▸ Or.inr ⟨y,hy,rfl⟩)
      simp [f,hy',ht'])
    have hh := congrFun hf x
    simp [f] at hh
  · intro h f g he
    funext x
    have hx : x ∈ S ∪ τ '' S := by rw [h]; exact mem_univ x
    rcases hx with hx|⟨y,hy,rfl⟩
    · exact (he x hx).1
    · exact (he y hy).2

end StacksFrontier.Examples.PairedInvolutionScreen
