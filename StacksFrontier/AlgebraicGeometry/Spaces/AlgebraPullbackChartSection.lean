module

public import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackSectionChartValue
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingForget
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackUnitValue

/-!
# The inverse image of an algebra sheaf, on underlying sheaves of sets

Let `g : Y ⟶ X` be a morphism of algebraic spaces and `A` a sheaf of `𝒪_X`-algebras.  The module
underlying the algebra pullback `g^*A = 𝒪_Y ⊗_{g⁻¹𝒪_X} g⁻¹A` is identified with the module
pullback `g^*(A_mod)` by
`AlgebraicGeometry.Space.underlyingModuleAlgebraPullbackModulePullbackIso`. This file computes the
transpose of that identification along the extension-of-scalars adjunction of Stacks 03CZ on
underlying sheaves of sets: it is the inverse image of `A` followed by the first inclusion
`g⁻¹A ⟶ g^*A` of the pushout, i.e. the ring-level map `AlgebraicGeometry.Space.algebraPullbackMap`.
This is the module-level half of the identification, on chart sections, of the module-level and
ring-level canonical sections of `g^*A` used for the base-change clause of Stacks 081V.

## Main results

* `moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv_eq`, in
  `Stacks.Sheaves.RingedToposModules`: on underlying sheaves of sets, the transpose along the
  pullback/pushforward adjunction of Stacks 03D7 is the transpose along the adjunction of the
  topoi of the transpose along Stacks 03CZ.
* `fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp`, in
  `Stacks.Sheaves.RingedToposModules`: transposes along Stacks 03CZ for `f♯`, whose extension of
  scalars ends in the sealed sheafification, and along
  `Stacks.FlatChangeOfRings.extendScalarsAdjunction`, which ends in Mathlib's, agree through the
  comparison `Stacks.Sheaves.RingedToposModules.extendScalarsFSharpIsoChangeOfRings`.
* `Stacks.SheafOfModules.AlgebraPushout.moduleSheafFunctor_map_pullbackComparison_comp`: on
  sheaves of sets, the three factors of the identification at Mathlib's sheafification compose to
  the first inclusion of the pushout.
* `moduleSheafFunctor_map_extendScalarsAdjunction_homEquiv_underlyingModuleIso`, in
  `AlgebraicGeometry.Space`: the transpose along Stacks 03CZ of those three factors is, on
  sheaves of sets, the inverse image of `A` followed by
  `AlgebraicGeometry.Space.algebraPullbackMap`.

## Implementation notes

`AlgebraicGeometry.Space.underlyingModuleAlgebraPullbackModulePullbackIso` begins with the
comparison of the sealed sheafification that `AlgebraicGeometry.Space.modulePullback` ends in with
Mathlib's; the remaining three factors, at Mathlib's sheafification, are named
`AlgebraicGeometry.Space.underlyingModuleAlgebraPullbackExtendScalarsIso`. Transposes are computed
for those three factors along `Stacks.FlatChangeOfRings.extendScalarsAdjunction` and carried to
the sealed adjunction `Stacks.Sheaves.RingedToposModules.fSharpAdjunction` by
`fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp`, whose content is
that the comparison carries one unit to the other.

The statements name the object of `Stacks.FlatChangeOfRings.extendScalarsAdjunction` exactly as
the factors of the identification produce it (the source of
`Stacks.Sheaves.RingedToposModules.pullbackModuleObjRestrictScalarsIso`), and the
codomain of the transposed map as the inverse image of the underlying sheaf of sets of `A`.
Other spellings of the same objects are definitionally equal, but checking that inside larger
terms is expensive for both the elaborator and the kernel. For the same reason the comparison of
`AlgebraicGeometry.Space.structurePullbackMap` with the comm-ring-sheaf form of the structure map
of the ringed topoi, which holds by definition, is made once, in
`AlgebraicGeometry.Space.fSharpAdjunction_homEquiv_comp_structurePullbackMap`, for an arbitrary
module and target.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
open Stacks.Sheaves.RingedToposModules

universe u u' u'' v v' w w'


/-- The transpose of a composite `L e ≫ eqToHom ≫ k` along an adjunction `L ⊣ R`, after a
functor `F`: it is `F e ≫ eqToHom ≫ F m` once the transpose of `k` is known to be `m`. -/
theorem _root_.CategoryTheory.Adjunction.map_homEquiv_mapIso_trans_eqToIso_trans_hom_of_eq
    {C D E : Type*} [Category C] [Category D] [Category E] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (F : C ⥤ E) {a a' b : C}
    (e : a ≅ a') (h : a' = b) {c : D} (k : L.obj b ≅ c) {m : b ⟶ R.obj c}
    (hk : adj.homEquiv _ _ k.hom = m) :
    F.map (adj.homEquiv _ _ ((L.mapIso e ≪≫ eqToIso (congrArg L.obj h) ≪≫ k).hom)) =
      F.map e.hom ≫ eqToHom (congrArg F.obj h) ≫ F.map m := by
  subst h hk
  simp [Adjunction.homEquiv_naturality_left]

namespace Stacks.Sheaves.RingedToposModules

variable {X : RingedSite.{u', v, w}} {Y : RingedSite.{u'', v', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- **On underlying sheaves of sets the transpose along Stacks 03D7 is the transpose along the
adjunction of the underlying topoi of the transpose along Stacks 03CZ.** -/
lemma moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv_eq
    {G : SheafOfModules.{w'} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)}
    {F : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    (k : f.pullbackModules.obj G ⟶ F) :
    (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((pullbackAdjPushforwardModules f).homEquiv G F k) =
      f.toToposHom.adj.homEquiv _ _
        ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf f.toToposHom
            (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))).map
          ((fSharpAdjunction f).homEquiv _ _ k)) :=
  (congrArg (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)).map
      (DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
        (inverseImageAdjDirectImageModules f.toToposHom
          (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
        (fSharpAdjunction f)) G) F) k)).trans
    (moduleSheafFunctor_map_inverseImageAdjDirectImageModules_homEquiv f.toToposHom
      (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) _)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- **The unit of Stacks 03CZ along `f♯`, read at Mathlib's sheafification.** The transpose along
`fSharpAdjunction f`, whose left adjoint `extendScalarsFSharp f` ends in the sealed
sheafification, of the comparison `extendScalarsFSharpIsoChangeOfRings f` with the extension of
scalars that ends in Mathlib's sheafification is the unit of
`Stacks.FlatChangeOfRings.extendScalarsAdjunction` along the comm-ring-sheaf form of `f♯`: this is
`homEquiv_extendScalarsIsoFlatExtendScalars_hom_app` at `fSharpCommRingSheaf f`. -/
theorem fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app
    (G : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))) :
    (fSharpAdjunction f).homEquiv G _ ((extendScalarsFSharpIsoChangeOfRings f).hom.app G) =
      (Stacks.FlatChangeOfRings.extendScalarsAdjunction (fSharpCommRingSheaf f)).unit.app G :=
  homEquiv_extendScalarsIsoFlatExtendScalars_hom_app (fSharpCommRingSheaf f) G

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- **Transposes along Stacks 03CZ for `f♯` at the sealed and at Mathlib's sheafification.** A
morphism `k` out of the extension of scalars along `f♯` that ends in Mathlib's sheafification,
`Stacks.FlatChangeOfRings.extendScalars (fSharpCommRingSheaf f)`, has the same transpose along
`Stacks.FlatChangeOfRings.extendScalarsAdjunction` as the morphism
`(extendScalarsFSharpIsoChangeOfRings f).hom.app G ≫ k` out of `extendScalarsFSharp f` has along
`fSharpAdjunction f`. -/
theorem fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp
    {G : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))}
    {F : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)}
    (k : (Stacks.FlatChangeOfRings.extendScalars (fSharpCommRingSheaf f)).obj G ⟶ F) :
    (fSharpAdjunction f).homEquiv G F ((extendScalarsFSharpIsoChangeOfRings f).hom.app G ≫ k) =
      (Stacks.FlatChangeOfRings.extendScalarsAdjunction (fSharpCommRingSheaf f)).homEquiv G F k :=
  ((fSharpAdjunction f).homEquiv_naturality_right _ k).trans
    ((congrArg (· ≫ _) (fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app f
      G)).trans
      ((Stacks.FlatChangeOfRings.extendScalarsAdjunction (fSharpCommRingSheaf f)).homEquiv_unit
        G F k).symm)

end Stacks.Sheaves.RingedToposModules

namespace Stacks.SheafOfModules.AlgebraPushout

open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
  Stacks.Sheaves.RingedToposModules

section PullbackComparison

universe uC vC uD vD ww

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] [K.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [HasWeakSheafify J AddCommGrpCat.{ww}] [J.WEqualsLocallyBijective AddCommGrpCat.{ww}]
  [HasWeakSheafify J CommRingCat.{ww}] [J.WEqualsLocallyBijective CommRingCat.{ww}]
  [HasPushouts (Sheaf J CommRingCat.{ww})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww)))

omit [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify J CommRingCat] [J.WEqualsLocallyBijective CommRingCat] in
/-- On underlying sheaves of sets, the interchange of inverse image and restriction of scalars,
the comparison `underlyingModule_inverseImage…`, and the first inclusion of the pushout of
`f⁻¹a` along `φ`, read as a map of modules, compose to that first inclusion. -/
theorem moduleSheafFunctor_map_pullbackComparison_comp
    {O Rt : Sheaf K CommRingCat.{ww}} (a : O ⟶ Rt) {R' : Sheaf J CommRingCat.{ww}}
    (φ : (inverseImageCommRingFunctor f).obj O ⟶ R')
    (h : (_root_.SheafOfModules.restrictScalars
          (pullbackRingSheafMap J f.inverseImage (Stacks.FlatChangeOfRings.ringSheafMap a))).obj
        (pullbackModuleObj J f.inverseImage (Stacks.SheafOfModules.Tensor.ringSheaf Rt)
          (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf Rt))) =
      underlyingModule_anySite (Under.mk ((inverseImageCommRingFunctor f).map a))) :
    (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf
        ((inverseImageCommRingFunctor f).obj O))).map
        (pullbackModuleObjRestrictScalarsIso J f.inverseImage
          (Stacks.FlatChangeOfRings.ringSheafMap a)
          (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf Rt))).symm.hom ≫
      eqToHom (congrArg (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf
        ((inverseImageCommRingFunctor f).obj O))).obj h) ≫
      (Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf
        ((inverseImageCommRingFunctor f).obj O))).map
        (pushoutInlModuleMap_anySite φ (Under.mk ((inverseImageCommRingFunctor f).map a))) =
      (sheafCompose J (forget CommRingCat.{ww})).map
        (pushout.inl ((inverseImageCommRingFunctor f).map a) φ) :=
  CategoryTheory.Sheaf.hom_ext_sections fun _ _ ↦ rfl

end PullbackComparison

end Stacks.SheafOfModules.AlgebraPushout

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The forward map of the identification of the module underlying `g^*A` with `g^*(A_mod)`,
unfolded into its two factors: the comparison of the two sheafifications, then the forward map of
`underlyingModuleAlgebraPullbackExtendScalarsIso`, the three factors at Mathlib's
sheafification. -/
theorem underlyingModuleAlgebraPullbackModulePullbackIso_hom_eq (g : Y ⟶ X)
    (A : AlgebraSheaf.{u, u} B S hS X.obj X.property) :
    (underlyingModuleAlgebraPullbackModulePullbackIso B S hS g A).hom =
      (extendScalarsFSharpIsoChangeOfRings (smallEtaleRingedToposModulesHom B S hS g)).hom.app
          ((inverseImageModules (smallEtaleRingedToposHom B S hS g).toToposHom
            (Stacks.SheafOfModules.Tensor.ringSheaf (structureSheaf B S hS X.obj X.property))).obj
              A.underlyingModule) ≫
        (underlyingModuleAlgebraPullbackExtendScalarsIso B S hS g A).hom :=
  rfl

/-- **The transpose along Stacks 03CZ of the identification of the module underlying `g^*A`
with `g^*(A_mod)` is, on sheaves of sets, the first inclusion `g⁻¹A ⟶ g^*A` of the pushout.**
The map transposed is the forward map of the last three factors of
`AlgebraicGeometry.Space.underlyingModuleAlgebraPullbackModulePullbackIso`, those at Mathlib's
sheafification, written out as they compose
`AlgebraicGeometry.Space.underlyingModuleAlgebraPullbackExtendScalarsIso`. -/
theorem moduleSheafFunctor_map_extendScalarsAdjunction_homEquiv_underlyingModuleIso
    (g : Y ⟶ X) (A : AlgebraSheaf.{u, u} B S hS X.obj X.property) :
    ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
        ((ringSheafPullback B S hS g).obj (structureSheaf B S hS X.obj X.property)))).map
      ((Stacks.FlatChangeOfRings.extendScalarsAdjunction (structurePullbackMap B S hS g)).homEquiv
        _
        ((algebraPullback B S hS g).obj A).underlyingModule
        ((Stacks.FlatChangeOfRings.extendScalars (structurePullbackMap B S hS g)).mapIso
            (Stacks.Sheaves.RingedToposModules.pullbackModuleObjRestrictScalarsIso
          (SmallEtale.topology B S hS Y.obj)
          ((smallEtaleRingedToposHom B S hS g).toToposHom).inverseImage
          (Stacks.FlatChangeOfRings.ringSheafMap
            (O₁ := structureSheaf B S hS X.obj X.property) (O₂ := A.right) A.hom)
          (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf A.right))).symm ≪≫
          eqToIso (congrArg (Stacks.FlatChangeOfRings.extendScalars
            (structurePullbackMap B S hS g)).obj
              (underlyingModule_inverseImageAlgebra B S hS g A).symm) ≪≫
          (underlyingModuleAlgebraPullbackIso B S hS g A).symm).hom) :
          (smallEtaleRingedToposHom B S hS g).toToposHom.inverseImage.obj
              ((sheafCompose (smallEtaleRingedTopos B S hS X).J (forget CommRingCat.{u})).obj
          (AlgebraSheaf.forget.obj A)) ⟶
            (sheafCompose (smallEtaleRingedTopos B S hS Y).J (forget CommRingCat.{u})).obj
              ((algebraPullback B S hS g ⋙ AlgebraSheaf.forget).obj A)) =
      (sheafCompose (smallEtaleRingedTopos B S hS Y).J (forget CommRingCat.{u})).map
        ((algebraPullbackMap B S hS g).app A) := by
  refine (Adjunction.map_homEquiv_mapIso_trans_eqToIso_trans_hom_of_eq
      (Stacks.FlatChangeOfRings.extendScalarsAdjunction (structurePullbackMap B S hS g))
      (Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
        ((ringSheafPullback B S hS g).obj (structureSheaf B S hS X.obj X.property))))
      (Stacks.Sheaves.RingedToposModules.pullbackModuleObjRestrictScalarsIso
          (SmallEtale.topology B S hS Y.obj)
          ((smallEtaleRingedToposHom B S hS g).toToposHom).inverseImage
          (Stacks.FlatChangeOfRings.ringSheafMap
            (O₁ := structureSheaf B S hS X.obj X.property) (O₂ := A.right) A.hom)
          (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf A.right))).symm
      (underlyingModule_inverseImageAlgebra B S hS g A).symm
      (underlyingModuleAlgebraPullbackIso B S hS g A).symm
      (Stacks.SheafOfModules.AlgebraPushout.homEquiv_extendScalarsComparison_anySite
        (structurePullbackMap B S hS g) (inverseImageAlgebra B S hS g A))).trans ?_
  exact Stacks.SheafOfModules.AlgebraPushout.moduleSheafFunctor_map_pullbackComparison_comp
    (smallEtaleRingedToposHom B S hS g).toToposHom A.hom (structurePullbackMap B S hS g)
    (underlyingModule_inverseImageAlgebra B S hS g A).symm

/-- `moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv_eq` (in
`Stacks.Sheaves.RingedToposModules`) for a morphism of algebraic spaces, with the sheaves of rings
spelled at the small étale sites: on underlying sheaves of sets, the transpose along Stacks 03D7 is
the transpose along the adjunction of the topoi of the transpose along
`Stacks.Sheaves.RingedToposModules.fSharpAdjunction`, the adjunction of Stacks 03CZ along `g♯`.
That adjunction ends in the sealed sheafification; its comparison with
`Stacks.FlatChangeOfRings.extendScalarsAdjunction`, which ends in Mathlib's, is
`fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp` (in
`Stacks.Sheaves.RingedToposModules`). -/
theorem moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv_fSharp (g : Y ⟶ X)
    {G : Modules.{u, u} B S hS X.obj X.property} {F : Modules.{u, u} B S hS Y.obj Y.property}
    (k : (modulePullback B S hS g).obj G ⟶ F) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS X)).map
        ((pullbackAdjPushforwardModules (smallEtaleRingedToposModulesHom B S hS g)).homEquiv
          G F k) =
      (smallEtaleRingedToposHom B S hS g).toToposHom.adj.homEquiv _ _
        ((Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
            ((ringSheafPullback B S hS g).obj (structureSheaf B S hS X.obj X.property)))).map
          ((fSharpAdjunction (smallEtaleRingedToposModulesHom B S hS g)).homEquiv _ _ k)) :=
  moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv_eq
    (smallEtaleRingedToposModulesHom B S hS g) k

/-- `fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp` (in
`Stacks.Sheaves.RingedToposModules`) for a morphism of algebraic spaces, at the inverse image of a
module and with Mathlib's extension of scalars along `structurePullbackMap`: a morphism `k` out of
`Stacks.FlatChangeOfRings.extendScalars (structurePullbackMap B S hS g)` has the same transpose
along `Stacks.FlatChangeOfRings.extendScalarsAdjunction` as the morphism
`(extendScalarsFSharpIsoChangeOfRings _).hom.app _ ≫ k` out of `(modulePullback B S hS g).obj M`
has along `Stacks.Sheaves.RingedToposModules.fSharpAdjunction`.

The module `M` and the target `F` are variables, so that the comparison of
`structurePullbackMap B S hS g` with the comm-ring-sheaf form of the structure map of the ringed
topoi, which holds by definition, is made once here rather than inside the statements this lemma
is applied to. -/
theorem fSharpAdjunction_homEquiv_comp_structurePullbackMap (g : Y ⟶ X)
    {M : Modules.{u, u} B S hS X.obj X.property}
    {F : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (structureSheaf B S hS Y.obj Y.property))}
    (k : (Stacks.FlatChangeOfRings.extendScalars (structurePullbackMap B S hS g)).obj
      ((inverseImageModules (smallEtaleRingedToposHom B S hS g).toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf (structureSheaf B S hS X.obj X.property))).obj
            M) ⟶ F) :
    (fSharpAdjunction (smallEtaleRingedToposModulesHom B S hS g)).homEquiv _ F
        ((extendScalarsFSharpIsoChangeOfRings (smallEtaleRingedToposModulesHom B S hS g)).hom.app
          _ ≫ k) =
      (Stacks.FlatChangeOfRings.extendScalarsAdjunction (structurePullbackMap B S hS g)).homEquiv
        ((inverseImageModules (smallEtaleRingedToposHom B S hS g).toToposHom
          (Stacks.SheafOfModules.Tensor.ringSheaf (structureSheaf B S hS X.obj X.property))).obj
              M) F k := by
  -- `apply` elaborates the lemma at its own spelling first and compares its conclusion with the
  -- statement only then; as a term the comparison would run while its arguments are elaborated.
  apply fSharpAdjunction_homEquiv_extendScalarsFSharpIsoChangeOfRings_hom_app_comp
    (smallEtaleRingedToposModulesHom B S hS g) k

end AlgebraicGeometry.Space

end
