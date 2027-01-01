module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Quot.QuotientFunctorPushoutSurjective

/-!
# Quotients over a pushout along a thickening

Stacks 08IW: in Situation 082M, let `Y' = Y ⊔_Z Z'` be a pushout of schemes over `B` along a
thickening `Z ⟶ Z'` and an affine morphism `Z ⟶ Y` (Stacks 07RT). Then the natural map
`Q_{F/X/B}(Y') ⟶ Q_{F/X/B}(Y) ×_{Q_{F/X/B}(Z)} Q_{F/X/B}(Z')` is bijective, and if `X ⟶ B` is
locally of finite presentation, so is the natural map for `Q^{fp}_{F/X/B}`.

## Main results

* `AlgebraicGeometry.Space.QuotientSituation.quotientsPushoutMap_bijective`: Stacks 08IW for
  `Q_{F/X/B}`.
* `AlgebraicGeometry.Space.QuotientSituation.finitePresentationQuotientsPushoutMap_bijective`:
  Stacks 08IW for `Q^{fp}_{F/X/B}`.

## References

* [Stacks Project, Tag 08IW](https://stacks.math.columbia.edu/tag/08IW)
* [Stacks Project, Tag 07RT](https://stacks.math.columbia.edu/tag/07RT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace QuotientSituation

variable (D : QuotientSituation B S hS)

variable {Z Z' Y₀ Y' : SchemesOver D.Y} (i : Z ⟶ Z') (f : Z ⟶ Y₀) (g : Z' ⟶ Y') (h : Y₀ ⟶ Y')
  (hpo : IsPushout ((BigFppfOver.toScheme B S hS).map i.left)
    ((BigFppfOver.toScheme B S hS).map f.left) ((BigFppfOver.toScheme B S hS).map g.left)
    ((BigFppfOver.toScheme B S hS).map h.left))
  (hi : Stacks.Thickenings.IsThickening ((BigFppfOver.toScheme B S hS).map i.left))
  (hf : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map f.left))

/-- **The natural map `Q^{fp}(Y') ⟶ Q^{fp}(Y) ×_{Q^{fp}(Z)} Q^{fp}(Z')`** of Stacks 08IW: a
finitely presented quotient over the pushout goes to its two pullbacks, which agree over `Z`. -/
def finitePresentationQuotientsPushoutMap :
    D.finitePresentationQuotientsFunctor.obj (op Y') →
      Types.PullbackObj (D.finitePresentationQuotientsFunctor.map f.op)
        (D.finitePresentationQuotientsFunctor.map i.op) :=
  fun K => ⟨(D.finitePresentationQuotientsFunctor.map h.op K,
    D.finitePresentationQuotientsFunctor.map g.op K), by
    change (D.finitePresentationQuotientsFunctor.map h.op ≫
        D.finitePresentationQuotientsFunctor.map f.op) K =
      (D.finitePresentationQuotientsFunctor.map g.op ≫
        D.finitePresentationQuotientsFunctor.map i.op) K
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      D.pushout_w i f g h hpo]⟩

/-- The action of `Q^{fp}_{F/X/Y}` on a morphism `m` of `(Sch/Y)ᵒᵖ` is pullback of quotients
along `m.unop`. -/
theorem finitePresentationQuotientsFunctor_map_val {T T' : (SchemesOver D.Y)ᵒᵖ} (m : T ⟶ T')
    (K : D.finitePresentationQuotientsFunctor.obj T) :
    (D.finitePresentationQuotientsFunctor.map m K : D.finitePresentationQuotients T'.unop).val =
      D.quotientPullback m.unop K.val :=
  rfl

/-- The component at `Y` of `finitePresentationQuotientsPushoutMap` is the pullback of quotients
along `h : Y ⟶ Y'`. -/
theorem finitePresentationQuotientsPushoutMap_val_fst_val
    (K : D.finitePresentationQuotientsFunctor.obj (op Y')) :
    ((D.finitePresentationQuotientsPushoutMap i f g h hpo K).val.1 :
      D.finitePresentationQuotients Y₀).val = D.quotientPullback h K.val :=
  D.finitePresentationQuotientsFunctor_map_val h.op K

/-- The component at `Z'` of `finitePresentationQuotientsPushoutMap` is the pullback of
quotients along `g : Z' ⟶ Y'`. -/
theorem finitePresentationQuotientsPushoutMap_val_snd_val
    (K : D.finitePresentationQuotientsFunctor.obj (op Y')) :
    ((D.finitePresentationQuotientsPushoutMap i f g h hpo K).val.2 :
      D.finitePresentationQuotients Z').val = D.quotientPullback g K.val :=
  D.finitePresentationQuotientsFunctor_map_val g.op K

include hpo hi hf in
/-- **Stacks 08IW**, for `Q_{F/X/B}`: for a pushout `Y' = Y ⊔_Z Z'` of schemes over `B` along a
thickening `Z ⟶ Z'` and an affine morphism `Z ⟶ Y`, the natural map
`Q_{F/X/B}(Y') ⟶ Q_{F/X/B}(Y) ×_{Q_{F/X/B}(Z)} Q_{F/X/B}(Z')` is bijective. -/
@[stacks 08IW]
theorem quotientsPushoutMap_bijective :
    Function.Bijective (D.quotientsPushoutMap i f g h hpo) :=
  ⟨D.quotientsPushoutMap_injective i f g h hpo hi hf,
    D.quotientsPushoutMap_surjective i f g h hpo hi hf⟩

include hpo hi hf in
/-- **Stacks 08IW**, for `Q^{fp}_{F/X/B}`: if moreover `X ⟶ B` is locally of finite
presentation, the natural map `Q^{fp}(Y') ⟶ Q^{fp}(Y) ×_{Q^{fp}(Z)} Q^{fp}(Z')` is
bijective. -/
@[stacks 08IW]
theorem finitePresentationQuotientsPushoutMap_bijective
    (hlfp : IsLocallyOfFinitePresentation B S hS D.f.hom) :
    Function.Bijective (D.finitePresentationQuotientsPushoutMap i f g h hpo) := by
  refine ⟨fun K₁ K₂ he => ?_, ?_⟩
  · have h₁ := congrArg (fun p => (p.val.1 : D.finitePresentationQuotients Y₀).val) he
    have h₂ := congrArg (fun p => (p.val.2 : D.finitePresentationQuotients Z').val) he
    rw [finitePresentationQuotientsPushoutMap_val_fst_val,
      finitePresentationQuotientsPushoutMap_val_fst_val] at h₁
    rw [finitePresentationQuotientsPushoutMap_val_snd_val,
      finitePresentationQuotientsPushoutMap_val_snd_val] at h₂
    exact Subtype.ext (le_antisymm
      (D.le_of_quotientPullback_eq i f g h hpo hi hf K₁.val K₂.val K₂.property.1 h₁ h₂)
      (D.le_of_quotientPullback_eq i f g h hpo hi hf K₂.val K₁.val K₁.property.1 h₁.symm h₂.symm))
  · rintro ⟨⟨KY, KZ⟩, hKK⟩
    have heq := congrArg Subtype.val hKK
    rw [finitePresentationQuotientsFunctor_map_val, finitePresentationQuotientsFunctor_map_val,
      Quiver.Hom.unop_op, Quiver.Hom.unop_op] at heq
    obtain ⟨K, hK, h₁, h₂, hfp⟩ := D.exists_quotientPullback_eq i f g h hpo hi hf KY.val KZ.val
      KY.property.1 KZ.property.1 heq
    exact ⟨⟨K, hK, hfp hlfp KY.property.2 KZ.property.2⟩, Subtype.ext (Prod.ext
      (Subtype.ext ((D.finitePresentationQuotientsPushoutMap_val_fst_val i f g h hpo _).trans h₁))
      (Subtype.ext ((D.finitePresentationQuotientsPushoutMap_val_snd_val i f g h hpo _).trans h₂)))⟩

end QuotientSituation

end AlgebraicGeometry.Space

end
