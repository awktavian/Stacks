module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Basic

public section

namespace StacksFrontier.FiniteCounting

variable {G X Y B : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G B]

/-- Equivariant boundary reads allow common frame changes to preserve exact gluing. -/
theorem equivariant_boundary_gluing (left : X → B) (right : Y → B)
    (hl : ∀ (g : G) x, left (g • x) = g • left x)
    (hr : ∀ (g : G) y, right (g • y) = g • right y)
    (g : G) (x : X) (y : Y) : left (g • x) = right (g • y) ↔ left x = right y := by
  rw [hl, hr]
  constructor
  · intro h
    simpa [smul_smul] using congrArg (fun z : B => g⁻¹ • z) h
  · exact congrArg (g • ·)

/-- An arrow fixes a glued pair precisely when it fixes both local pieces. -/
theorem pair_stabilizer_inter (x : X) (y : Y) :
    {g : G | ((g • x, g • y) : X × Y) = (x, y)} =
      {g : G | g • x = x} ∩ {g : G | g • y = y} := by
  ext g
  simp [Prod.mk.injEq]

/-- Separate permutation witnesses need not be a common witness. -/
theorem independent_orbits_lose_diagonal {
    U : Type*} {a b : U} (hab : a ≠ b) :
    (∃ σ : Equiv.Perm U, σ a = a) ∧
      (∃ σ : Equiv.Perm U, σ a = b) ∧
        ¬ ∃ σ : Equiv.Perm U, (σ a, σ a) = (a, b) := by
  classical
  exact ⟨⟨Equiv.refl U, rfl⟩, ⟨Equiv.swap a b, Equiv.swap_apply_left _ _⟩,
    fun ⟨_, h⟩ => hab ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)⟩

/-- Orbit representatives preserve all feasible objective values if both the
predicate and objective respect the same group action. -/
theorem orbit_representatives_preserve_values {S V : Type*} [MulAction G S]
    (reps : Set S) (feasible : S → Prop) (score : S → V)
    (covers : ∀ x, ∃ g : G, ∃ r ∈ reps, g • r = x)
    (hp : ∀ (g : G) x, feasible (g • x) ↔ feasible x)
    (hs : ∀ (g : G) x, score (g • x) = score x) (v : V) :
    (∃ x, feasible x ∧ score x = v) ↔ ∃ r ∈ reps, feasible r ∧ score r = v := by
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨g, r, hr, he⟩ := covers x
    rw [← he, hp] at hx
    rw [← he, hs] at hv
    exact ⟨r, hr, hx, hv⟩
  · rintro ⟨r, _, hr, hv⟩
    exact ⟨r, hr, hv⟩

#print axioms orbit_representatives_preserve_values
#print axioms equivariant_boundary_gluing
#print axioms pair_stabilizer_inter
#print axioms independent_orbits_lose_diagonal

end StacksFrontier.FiniteCounting
