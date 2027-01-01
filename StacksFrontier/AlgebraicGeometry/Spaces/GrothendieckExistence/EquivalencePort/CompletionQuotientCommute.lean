module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.AuxiliaryIdealTorsionSystem

attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

namespace AlgebraicGeometry.Space.C1573
end AlgebraicGeometry.Space.C1573

/-!
# Completion commutes with reduction modulo a power of a second ideal

For a coherent `𝒪_X`-module `M` and a quasi-coherent sheaf of ideals `𝓚`, the completion of
`M / 𝓚^e M` along `𝓘` is the reduction modulo `𝓚^e` of the completion of `M`
(`AlgebraicGeometry.Space.C1573.completionQuotientIso`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

open _root_.AlgebraicGeometry.Space.C1573
variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (𝓘 𝓚 : (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule)

/-- Morphisms out of `(M / 𝓚^e) / 𝓘^m` agree if they agree after the projections from `M`. -/
private theorem adicQuotient_quotient_hom_ext {e m : ℕ} {M : Modules.{u, u} B S hS F hF}
    {T : Modules.{u, u} B S hS F hF}
    {f g : smallEtaleAdicQuotient B S hS F hF 𝓘 m (smallEtaleAdicQuotient B S hS F hF 𝓚 e M) ⟶ T}
    (h : smallEtaleAdicQuotientProjection B S hS F hF 𝓚 e M ≫
        smallEtaleAdicQuotientProjection B S hS F hF 𝓘 m _ ≫ f =
      smallEtaleAdicQuotientProjection B S hS F hF 𝓚 e M ≫
        smallEtaleAdicQuotientProjection B S hS F hF 𝓘 m _ ≫ g) : f = g :=
  (cancel_epi (smallEtaleAdicQuotientProjection B S hS F hF 𝓚 e M ≫
    smallEtaleAdicQuotientProjection B S hS F hF 𝓘 m _)).1 h

/-- The commutation isomorphism is compatible with the transition maps of the `𝓘`-adic towers. -/
theorem C1573.adicQuotientCommHom_naturality (e n : ℕ) (M : Modules.{u, u} B S hS F hF) :
    adicQuotientCommHom B S hS F hF 𝓘 𝓚 e (n + 1) M ≫
        smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓚 e
          (smallEtaleAdicQuotientTransition B S hS F hF 𝓘 n M) =
      smallEtaleAdicQuotientTransition B S hS F hF 𝓘 n (smallEtaleAdicQuotient B S hS F hF 𝓚 e M) ≫
        adicQuotientCommHom B S hS F hF 𝓘 𝓚 e n M := by
  refine adicQuotient_quotient_hom_ext B S hS F hF 𝓘 𝓚 ?_
  simp [reassoc_of% (smallEtaleAdicQuotientProjection_comp_transition B S hS F hF 𝓘 n M),
    reassoc_of% (smallEtaleAdicQuotientProjection_comp_transition B S hS F hF 𝓘 n
      (smallEtaleAdicQuotient B S hS F hF 𝓚 e M))]

/-- The transition map from stage `n + 1` to stage `n` of the `𝓘`-adic system of `M` is the
transition map `smallEtaleAdicQuotientTransition` between the corresponding quotients of `M`. -/
theorem C1573.adicQuotientSystem_map_succ (M : Modules.{u, u} B S hS F hF) (n : ℕ) :
    (adicQuotientSystem B S hS F hF 𝓘 M).map (homOfLE (Nat.le_add_right n 1)).op =
      smallEtaleAdicQuotientTransition B S hS F hF 𝓘 (n + 1) M :=
  (adicQuotientSystem_map B S hS F hF 𝓘 M _).trans
    (smallEtaleAdicQuotientTransition_eq B S hS F hF 𝓘 M n).symm

/-- The level-`n` component `(M / 𝓚^e M) / 𝓘^(n+1) ⟶ (M / 𝓘^(n+1) M) / 𝓚^e` of
`AlgebraicGeometry.Space.C1573.completionQuotientIso`, typed by the two systems. -/
def C1573.completionQuotientHomApp (e : ℕ) (M : Modules.{u, u} B S hS F hF) (n : ℕ) :
    (adicQuotientSystem B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M)).obj (op n) ⟶
      (quotientSystem B S hS F hF 𝓚 (adicQuotientSystem B S hS F hF 𝓘 M) e).obj (op n) :=
  adicQuotientCommHom B S hS F hF 𝓘 𝓚 e (n + 1) M

/-- The level-`n` component `(M / 𝓘^(n+1) M) / 𝓚^e ⟶ (M / 𝓚^e M) / 𝓘^(n+1)` of the inverse of
`AlgebraicGeometry.Space.C1573.completionQuotientIso`, typed by the two systems. -/
def C1573.completionQuotientInvApp (e : ℕ) (M : Modules.{u, u} B S hS F hF) (n : ℕ) :
    (quotientSystem B S hS F hF 𝓚 (adicQuotientSystem B S hS F hF 𝓘 M) e).obj (op n) ⟶
      (adicQuotientSystem B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M)).obj (op n) :=
  adicQuotientCommHom B S hS F hF 𝓚 𝓘 (n + 1) e M

/-- The components `completionQuotientHomApp` commute with the transition maps. -/
theorem C1573.completionQuotientHomApp_naturality (e n : ℕ) (M : Modules.{u, u} B S hS F hF) :
    (adicQuotientSystem B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M)).map
        (homOfLE (Nat.le_add_right n 1)).op ≫ completionQuotientHomApp B S hS F hF 𝓘 𝓚 e M n =
      completionQuotientHomApp B S hS F hF 𝓘 𝓚 e M (n + 1) ≫
        (quotientSystem B S hS F hF 𝓚 (adicQuotientSystem B S hS F hF 𝓘 M) e).map
          (homOfLE (Nat.le_add_right n 1)).op :=
  (congrArg (· ≫ adicQuotientCommHom B S hS F hF 𝓘 𝓚 e (n + 1) M)
    (adicQuotientSystem_map_succ B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M) n)).trans
  ((adicQuotientCommHom_naturality B S hS F hF 𝓘 𝓚 e (n + 1) M).symm.trans
    (congrArg (adicQuotientCommHom B S hS F hF 𝓘 𝓚 e (n + 1 + 1) M ≫
      smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓚 e ·)
      (adicQuotientSystem_map_succ B S hS F hF 𝓘 M n).symm))

/-- The components `completionQuotientInvApp` commute with the transition maps. -/
theorem C1573.completionQuotientInvApp_naturality (e n : ℕ) (M : Modules.{u, u} B S hS F hF) :
    (quotientSystem B S hS F hF 𝓚 (adicQuotientSystem B S hS F hF 𝓘 M) e).map
        (homOfLE (Nat.le_add_right n 1)).op ≫ completionQuotientInvApp B S hS F hF 𝓘 𝓚 e M n =
      completionQuotientInvApp B S hS F hF 𝓘 𝓚 e M (n + 1) ≫
        (adicQuotientSystem B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M)).map
          (homOfLE (Nat.le_add_right n 1)).op :=
  (congrArg (smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓚 e · ≫
      adicQuotientCommHom B S hS F hF 𝓚 𝓘 (n + 1) e M)
    (adicQuotientSystem_map_succ B S hS F hF 𝓘 M n)).trans
  (((Iso.comp_inv_eq (adicQuotientCommIso B S hS F hF 𝓘 𝓚 e (n + 1) M)).2
    (((Iso.eq_inv_comp (adicQuotientCommIso B S hS F hF 𝓘 𝓚 e (n + 1 + 1) M)).2
      (adicQuotientCommHom_naturality B S hS F hF 𝓘 𝓚 e (n + 1) M)).trans
      (Category.assoc _ _ _).symm)).trans
    (congrArg (adicQuotientCommHom B S hS F hF 𝓚 𝓘 (n + 1 + 1) e M ≫ ·)
      (adicQuotientSystem_map_succ B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M)
        n).symm))

/-- **The completion of `M / 𝓚^e M` is the reduction modulo `𝓚^e` of the completion of `M`.** -/
def C1573.completionQuotientIso (e : ℕ) (M : Modules.{u, u} B S hS F hF) :
    adicQuotientSystem B S hS F hF 𝓘 (smallEtaleAdicQuotient B S hS F hF 𝓚 e M) ≅
      quotientSystem B S hS F hF 𝓚 (adicQuotientSystem B S hS F hF 𝓘 M) e where
  hom := NatTrans.ofOpSequence (completionQuotientHomApp B S hS F hF 𝓘 𝓚 e M)
    (completionQuotientHomApp_naturality B S hS F hF 𝓘 𝓚 e · M)
  inv := NatTrans.ofOpSequence (completionQuotientInvApp B S hS F hF 𝓘 𝓚 e M)
    (completionQuotientInvApp_naturality B S hS F hF 𝓘 𝓚 e · M)
  hom_inv_id := NatTrans.ext (funext fun n =>
    (adicQuotientCommIso B S hS F hF 𝓘 𝓚 e (n.unop + 1) M).hom_inv_id)
  inv_hom_id := NatTrans.ext (funext fun n =>
    (adicQuotientCommIso B S hS F hF 𝓘 𝓚 e (n.unop + 1) M).inv_hom_id)

section Natural

variable (e m : ℕ)

/-- The commutation map is natural in the module. -/
theorem C1573.adicQuotientCommHom_natural {M N : Modules.{u, u} B S hS F hF} (φ : M ⟶ N) :
    adicQuotientCommHom B S hS F hF 𝓘 𝓚 e m M ≫
        smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓚 e
          (smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓘 m φ) =
      smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓘 m
          (smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓚 e φ) ≫
        adicQuotientCommHom B S hS F hF 𝓘 𝓚 e m N := by
  refine adicQuotient_quotient_hom_ext B S hS F hF 𝓘 𝓚 ?_
  simp only [adicQuotientCommHom_spec_assoc,
    smallEtaleAdicQuotientProjection_mapOfHom_assoc, adicQuotientCommHom_spec,
    smallEtaleAdicQuotientProjection_mapOfHom]

/-- The commutation map is compatible with the transition maps in the second ideal. -/
theorem C1573.adicQuotientCommHom_transition (M : Modules.{u, u} B S hS F hF) :
    adicQuotientCommHom B S hS F hF 𝓘 𝓚 (e + 1) m M ≫
        smallEtaleAdicQuotientTransition B S hS F hF 𝓚 e
          (smallEtaleAdicQuotient B S hS F hF 𝓘 m M) =
      smallEtaleAdicQuotientMapOfHom B S hS F hF 𝓘 m
          (smallEtaleAdicQuotientTransition B S hS F hF 𝓚 e M) ≫
        adicQuotientCommHom B S hS F hF 𝓘 𝓚 e m M := by
  refine adicQuotient_quotient_hom_ext B S hS F hF 𝓘 𝓚 ?_
  have h1 := smallEtaleAdicQuotientProjection_comp_transition B S hS F hF 𝓚 e
    (smallEtaleAdicQuotient B S hS F hF 𝓘 m M)
  have h2 := smallEtaleAdicQuotientProjection_comp_transition B S hS F hF 𝓚 e M
  simp only [adicQuotientCommHom_spec_assoc,
    smallEtaleAdicQuotientProjection_mapOfHom_assoc, reassoc_of% h2, adicQuotientCommHom_spec]
  exact congrArg (smallEtaleAdicQuotientProjection B S hS F hF 𝓘 m M ≫ ·) h1

end Natural

end AlgebraicGeometry.Space

end
