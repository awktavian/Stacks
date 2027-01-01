module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Basic

/-!
# Strongly cartesian morphisms of quasi-coherent modules

A morphism of the category of quasi-coherent modules over a scheme `S`, fibred over the big
fppf category of `S`, is strongly cartesian exactly when the adjoint map from the pullback of
the target module to the source module is an isomorphism.

## Main results

* `Stacks.QCoh.isStronglyCartesian_iff`: the characterisation of the strongly cartesian
  arrows.

## Implementation notes

The morphism of schemes underlying an arrow is recovered from the hom-set description
`Stacks.QCoh.homEquivPullbackHom` of Stacks 04U2, and the comparison map is the pullback-hom
component of the same description; strong cartesianness is taken with respect to the
projection to the big fppf category of `S`.

Both directions go through the same calculation: an arrow is strongly cartesian precisely
when, for every quasi-coherent module `K` on the source scheme, composing with the comparison
map is a bijection from the morphisms out of the source module to the morphisms out of the
pullback of the target module. Applied to the pullback itself this produces an inverse of the
comparison map, and conversely the existence of an inverse supplies the unique factorisation
through the universal property.

## References

* [Stacks Project, Tag 04U3](https://stacks.math.columbia.edu/tag/04U3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Stacks.QCoh

universe u

variable {B : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {A C : Object B S hS} (m : A ⟶ C)

/-- The base morphism of the `f`-map of an arrow is its image under the projection, up to the
identification of the projection with the base. -/
private theorem homEquivFMap_fst_eq (A C : Object B S hS) (m : A ⟶ C) :
    (homEquivFMap m).1 =
      eqToHom (projection_obj A).symm ≫ (projection (B := B) (S := S) (hS := hS)).map m ≫
        eqToHom (projection_obj C) := by
  simp [projection_map]

/-- The base morphism recorded by `homEquivPullbackHom` is the image of the arrow under the
projection, up to the identification of the projection with the base. -/
private theorem base_eq (A C : Object B S hS) (m : A ⟶ C) :
    (homEquivPullbackHom A C m).1 =
      eqToHom (projection_obj A).symm ≫ (projection (B := B) (S := S) (hS := hS)).map m ≫
        eqToHom (projection_obj C) :=
  (homEquivPullbackHom_apply_fst m).trans (homEquivFMap_fst_eq A C m)

/-- An arrow lies over a morphism of the base exactly when its `f`-map has that morphism as base,
up to the identification of the projection with the base. -/
private theorem isHomLift_iff_homEquivFMap_fst {X Y : Object B S hS}
    (h : (projection (B := B) (S := S) (hS := hS)).obj X ⟶
      (projection (B := B) (S := S) (hS := hS)).obj Y) (φ : X ⟶ Y) :
    (projection (B := B) (S := S) (hS := hS)).IsHomLift h φ ↔
      (homEquivFMap φ).1 =
        eqToHom (projection_obj X).symm ≫ h ≫ eqToHom (projection_obj Y) := by
  refine ⟨fun _ => (homEquivFMap_fst_eq X Y φ).trans ?_, fun h' => ?_⟩
  · rw [← IsHomLift.eq_of_isHomLift (f := h) (φ := φ)]
  · have hmap : (projection (B := B) (S := S) (hS := hS)).map φ = h :=
      (cancel_mono _).mp ((cancel_epi _).mp ((homEquivFMap_fst_eq X Y φ).symm.trans h'))
    subst hmap
    exact Functor.IsHomLift.map φ

/-- The `f`-map of an arrow is given by its base morphism and the adjoint of its comparison map. -/
private theorem homEquivFMap_eq_sigma (A C : Object B S hS) (m : A ⟶ C) :
    homEquivFMap m =
      ⟨(homEquivPullbackHom A C m).1,
        (Scheme.Modules.pullbackPushforwardAdjunction
          (Object.schemeMap (homEquivPullbackHom A C m).1)).homEquiv
            C.module A.module (homEquivPullbackHom A C m).2⟩ :=
  FMap.ext (homEquivPullbackHom_apply_fst m).symm
    (congrArg Arrow.mk (Equiv.apply_symm_apply _ _).symm)

/-- If the adjoint of an `f`-map out of a pullback is an isomorphism, then every `f`-map over a
composite factors uniquely through it. This is the module-theoretic content of strong
cartesianness. -/
private theorem pullbackAdjoint_factor
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (h : Z ⟶ X)
    (F : X.Modules) (G : Y.Modules) (K : Z.Modules)
    (α : ((Scheme.Modules.pullback f).obj G) ⟶ F) [IsIso α]
    (β : G ⟶ (Scheme.Modules.pushforward (h ≫ f)).obj K) :
    ∃! γ : F ⟶ (Scheme.Modules.pushforward h).obj K,
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv G F α ≫
        (Scheme.Modules.pushforward f).map γ =
          β ≫ (Scheme.Modules.pushforwardComp h f).inv.app K := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let δ := (adj.homEquiv G ((Scheme.Modules.pushforward h).obj K)).symm
    (β ≫ (Scheme.Modules.pushforwardComp h f).inv.app K)
  let γ : F ⟶ (Scheme.Modules.pushforward h).obj K := inv α ≫ δ
  have hγ : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv G F α ≫
      (Scheme.Modules.pushforward f).map γ =
      β ≫ (Scheme.Modules.pushforwardComp h f).inv.app K := by
    rw [← adj.homEquiv_naturality_right]
    simp [γ, δ, adj]
  refine ⟨γ, hγ, fun γ' hγ' => (cancel_epi α).mp <|
    (adj.homEquiv G ((Scheme.Modules.pushforward h).obj K)).injective ?_⟩
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  exact hγ'.trans hγ.symm

/-- If the adjoint of the module component of an `f`-map `⟨f, _⟩` is an isomorphism, then every
`f`-map over a composite `g₀ ≫ f` factors uniquely through it over `g₀`. -/
theorem FMap.existsUnique_comp_of_isIso {X A C : Object B S hS} (f : A.base ⟶ C.base)
    (α : (Scheme.Modules.pullback (Object.schemeMap f)).obj C.module ⟶ A.module) [IsIso α]
    (g₀ : X.base ⟶ A.base)
    (ρ : C.module ⟶ (Scheme.Modules.pushforward (Object.schemeMap (g₀ ≫ f))).obj X.module) :
    ∃! γ : A.module ⟶ (Scheme.Modules.pushforward (Object.schemeMap g₀)).obj X.module,
      FMap.comp (⟨g₀, γ⟩ : FMap X A) ⟨f, (Scheme.Modules.pullbackPushforwardAdjunction
        (Object.schemeMap f)).homEquiv C.module A.module α⟩ = (⟨g₀ ≫ f, ρ⟩ : FMap X C) := by
  have he : Object.schemeMap (g₀ ≫ f) = Object.schemeMap g₀ ≫ Object.schemeMap f := by
    simp [Object.schemeMap]
  let beta : C.module ⟶
      (Scheme.Modules.pushforward (Object.schemeMap g₀ ≫ Object.schemeMap f)).obj X.module :=
    ρ ≫ (Scheme.Modules.pushforwardCongr he).hom.app X.module
  obtain ⟨γ, hγ, hγuniq⟩ := pullbackAdjoint_factor
    (Object.schemeMap f) (Object.schemeMap g₀) A.module C.module X.module α beta
  refine ⟨γ, ?_, fun γ' hγ' => hγuniq γ' ?_⟩
  · refine congrArg (Sigma.mk _) ?_
    cases he
    dsimp [FMap.comp]
    dsimp [beta] at hγ
    rw [← Category.assoc, hγ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  · have hcomponent' :
        (Scheme.Modules.pullbackPushforwardAdjunction (Object.schemeMap f)).homEquiv
            C.module A.module α ≫ (Scheme.Modules.pushforward (Object.schemeMap f)).map γ' ≫
          (Scheme.Modules.pushforwardComp
            (Object.schemeMap g₀) (Object.schemeMap f)).hom.app X.module ≫
          (Scheme.Modules.pushforwardCongr he.symm).inv.app X.module = ρ := by
      simpa [FMap.comp] using (sigma_mk_injective hγ' :)
    have hpost := congrArg (fun z => z ≫
        (Scheme.Modules.pushforwardCongr he).hom.app X.module ≫
        (Scheme.Modules.pushforwardComp
          (Object.schemeMap g₀) (Object.schemeMap f)).inv.app X.module) hcomponent'
    simpa [beta, Category.assoc] using hpost

/-- An arrow whose comparison map is an isomorphism is strongly cartesian. -/
private theorem isStronglyCartesian_of_isIso
    (hα : IsIso ((homEquivPullbackHom A C m).2)) :
    (projection (B := B) (S := S) (hS := hS)).IsStronglyCartesian
      ((projection (B := B) (S := S) (hS := hS)).map m) m := by
  classical
  let p := projection (B := B) (S := S) (hS := hS)
  let e := homEquivPullbackHom A C m
  have : IsIso e.2 := hα
  have : p.IsHomLift (p.map m) m := Functor.IsHomLift.map m
  refine { universal_property' := ?_ }
  intro X g τ hτ
  have hrawM := homEquivFMap_eq_sigma A C m
  rcases hraw : homEquivFMap τ with ⟨rawBase, rawMod⟩
  let rA : p.obj A = A.base := projection_obj A
  let rC : p.obj C = C.base := projection_obj C
  let rX : p.obj X = X.base := projection_obj X
  let g₀ : X.base ⟶ A.base := eqToHom rX.symm ≫ g ≫ eqToHom rA
  have hbaseM : e.1 = eqToHom rA.symm ≫ p.map m ≫ eqToHom rC := base_eq A C m
  obtain rfl : rawBase = g₀ ≫ e.1 :=
    ((congrArg Sigma.fst hraw).symm.trans
      ((isHomLift_iff_homEquivFMap_fst _ τ).mp hτ)).trans (by
      rw [hbaseM]
      simp [g₀, p, Category.assoc])
  obtain ⟨γ, hγ, hγuniq⟩ := FMap.existsUnique_comp_of_isIso e.1 e.2 g₀ rawMod
  let χ : X ⟶ A := homEquivFMap.symm ⟨g₀, γ⟩
  have hχraw : homEquivFMap χ = ⟨g₀, γ⟩ := Equiv.apply_symm_apply _ _
  have hχlift : p.IsHomLift g χ :=
    (isHomLift_iff_homEquivFMap_fst g χ).mpr ((congrArg Sigma.fst hχraw).trans rfl)
  have hcomp : χ ≫ m = τ := by
    apply homEquivFMap.injective
    calc
      _ = FMap.comp (homEquivFMap χ) (homEquivFMap m) := homEquivFMap_comp χ m
      _ = _ := by rwa [hχraw, hrawM, hraw]
  refine ⟨χ, ⟨hχlift, hcomp⟩, fun χ' hχ' => ?_⟩
  rcases hχ'raw : homEquivFMap χ' with ⟨rawχ'Base, rawχ'Mod⟩
  obtain rfl : rawχ'Base = g₀ :=
    (congrArg Sigma.fst hχ'raw).symm.trans ((isHomLift_iff_homEquivFMap_fst g χ').mp hχ'.1)
  have hc := homEquivFMap_comp χ' m
  rw [hχ'.2, hraw, hχ'raw, hrawM] at hc
  apply homEquivFMap.injective
  rw [hχ'raw, hχraw, hγuniq rawχ'Mod hc.symm]

/-- A quasi-coherent module is identified with its pushforward along the identity of the base; the
morphism of this isomorphism is the module map of the identity `f`-map. -/
private noncomputable def pushforwardIdIso (E : Object B S hS) :
    E.module ≅ (Scheme.Modules.pushforward (Object.schemeMap (𝟙 E.base))).obj E.module :=
  (Scheme.Modules.pushforwardId _).symm.app E.module ≪≫
    (Scheme.Modules.pushforwardCongr rfl).symm.app E.module

/-- An `f`-map from a second quasi-coherent module on the same scheme, over the identity of the
base: the module map followed by the identification of the module with its pushforward along the
identity. -/
private noncomputable def fiberHom
    (K : ((BigFppfOver.toScheme B S hS).obj A.base).Modules)
    (hK : K.IsQuasicoherent) (γ : A.module ⟶ K) : FMap ⟨A.base, K, hK⟩ A :=
  ⟨𝟙 A.base, γ ≫ (pushforwardIdIso (⟨A.base, K, hK⟩ : Object B S hS)).hom⟩

/-- Composing with an `f`-map over the identity of the base pushes the module map forward. -/
private lemma fiberHom_comp
    (K : ((BigFppfOver.toScheme B S hS).obj A.base).Modules)
    (hK : K.IsQuasicoherent) (γ : A.module ⟶ K) (n : FMap A C) :
    FMap.comp (fiberHom K hK γ) n =
      ⟨n.1, n.2 ≫ (Scheme.Modules.pushforward (Object.schemeMap n.1)).map γ⟩ := by
  refine FMap.ext (Category.id_comp n.1) (congrArg Arrow.mk ?_)
  dsimp [FMap.comp, fiberHom, pushforwardIdIso]
  simp [Stacks.Modules.pushforwardId_inv_app, Stacks.Modules.pushforwardComp_hom_app,
    Stacks.Modules.pushforwardCongr_rfl_inv_app, Stacks.Modules.pushforward_id_obj,
    Stacks.Modules.pushforward_comp_obj]

/-- Different module maps give different `f`-maps over the identity of the base. -/
private lemma fiberHom_injective
    (K : ((BigFppfOver.toScheme B S hS).obj A.base).Modules)
    (hK : K.IsQuasicoherent) : Function.Injective (fiberHom (A := A) K hK) :=
  fun _ _ h => (Iso.cancel_iso_hom_right _ _ _).mp (sigma_mk_injective h :)

/-- Every `f`-map over the identity of the base comes from a module map. -/
private lemma exists_fiberHom
    (K : ((BigFppfOver.toScheme B S hS).obj A.base).Modules)
    (hK : K.IsQuasicoherent) (χ : FMap ⟨A.base, K, hK⟩ A)
    (hχ : χ.1 = 𝟙 A.base) : ∃ γ, fiberHom K hK γ = χ := by
  rcases χ with ⟨g, φ⟩
  obtain rfl : g = 𝟙 A.base := hχ
  exact ⟨φ ≫ (pushforwardIdIso (⟨A.base, K, hK⟩ : Object B S hS)).inv,
    congrArg (Sigma.mk _) (by simp)⟩

/-- For a strongly cartesian arrow, composing with the comparison map is a bijection from the
module maps out of the source module to the module maps out of the pullback of the target
module. -/
private lemma existsUnique_moduleFactor
    (hsc : (projection (B := B) (S := S) (hS := hS)).IsStronglyCartesian
      ((projection (B := B) (S := S) (hS := hS)).map m) m)
    (K : ((BigFppfOver.toScheme B S hS).obj A.base).Modules)
    (hK : K.IsQuasicoherent)
    (δ : (Scheme.Modules.pullback (Object.schemeMap
      (homEquivPullbackHom A C m).1)).obj C.module ⟶ K) :
    ∃! γ : A.module ⟶ K, (homEquivPullbackHom A C m).2 ≫ γ = δ := by
  classical
  let p := projection (B := B) (S := S) (hS := hS)
  let e := homEquivPullbackHom A C m
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Object.schemeMap e.1)
  let E : Object B S hS := ⟨A.base, K, hK⟩
  let rE := projection_obj E
  let rA := projection_obj A
  let g : p.obj E ⟶ p.obj A := eqToHom rE ≫ eqToHom rA.symm
  let τ : E ⟶ C := homEquivFMap.symm ⟨e.1, adj.homEquiv C.module K δ⟩
  let v (γ : A.module ⟶ K) : E ⟶ A := homEquivFMap.symm (fiberHom K hK γ)
  have hg : eqToHom rE.symm ≫ g ≫ eqToHom rA = 𝟙 A.base := by simp [g, E]
  have hv (γ : A.module ⟶ K) : p.IsHomLift g (v γ) :=
    (isHomLift_iff_homEquivFMap_fst g (v γ)).mpr ((congrArg Sigma.fst
      (Equiv.apply_symm_apply homEquivFMap (fiberHom K hK γ))).trans hg.symm)
  have ht : p.IsHomLift (g ≫ p.map m) τ := by
    have hh : p.map τ = g ≫ p.map m := by
      simp [p, projection_map, τ, g, e, homEquivPullbackHom]
    rw [← hh]
    exact Functor.IsHomLift.map τ
  have hrawm := homEquivFMap_eq_sigma A C m
  have hfac (γ : A.module ⟶ K) : v γ ≫ m = τ ↔ e.2 ≫ γ = δ := by
    have hc : homEquivFMap (v γ ≫ m) = ⟨e.1, adj.homEquiv C.module K (e.2 ≫ γ)⟩ := by
      rw [homEquivFMap_comp]
      simp only [v, Equiv.apply_symm_apply]
      rw [hrawm, fiberHom_comp]
      congr 1
    rw [← (homEquivFMap (A := E) (C := C)).injective.eq_iff, hc]
    simp only [τ, Equiv.apply_symm_apply]
    exact ⟨fun h => (adj.homEquiv C.module K).injective (sigma_mk_injective h :),
      fun h => by rw [h]⟩
  obtain ⟨χ, ⟨hχ, hχcomp⟩, huniq⟩ := hsc.universal_property' g τ
  have hχbase : (homEquivFMap χ).1 = 𝟙 A.base :=
    ((isHomLift_iff_homEquivFMap_fst g χ).mp hχ).trans hg
  obtain ⟨γ, hγ⟩ := exists_fiberHom K hK (homEquivFMap χ) hχbase
  have hvγ : v γ = χ := by
    apply homEquivFMap.injective
    simpa [v] using hγ
  refine ⟨γ, (hfac γ).mp (by simpa [hvγ] using hχcomp), fun γ' hγ' => ?_⟩
  apply fiberHom_injective K hK
  have hh : v γ' = v γ := (huniq (v γ') ⟨hv γ', (hfac γ').mpr hγ'⟩).trans hvγ.symm
  simpa [v] using congrArg homEquivFMap hh

/-- **Stacks 04U3.** An arrow of quasi-coherent modules is strongly cartesian if and only if
its canonical pullback comparison map is an isomorphism. -/
@[stacks 04U3]
public theorem isStronglyCartesian_iff :
    (projection (B := B) (S := S) (hS := hS)).IsStronglyCartesian
      ((projection (B := B) (S := S) (hS := hS)).map m) m ↔
      IsIso ((homEquivPullbackHom A C m).2) := by
  refine ⟨fun hsc => ?_, isStronglyCartesian_of_isIso m⟩
  let e := homEquivPullbackHom A C m
  let F := (Scheme.Modules.pullback (Object.schemeMap e.1)).obj C.module
  obtain ⟨γ, hγ, _⟩ := existsUnique_moduleFactor m hsc F
    (Stacks.Modules.isQuasicoherent_pullback _ C.module C.quasicoherent) (𝟙 F)
  obtain ⟨η, _, hη⟩ := existsUnique_moduleFactor m hsc A.module A.quasicoherent e.2
  have hγ' : γ ≫ e.2 = 𝟙 A.module := by
    apply (hη _ ?_).trans (hη (𝟙 A.module) (Category.comp_id e.2)).symm
    rw [← Category.assoc, hγ, Category.id_comp]
  exact ⟨⟨γ, hγ, hγ'⟩⟩

end Stacks.QCoh

end
