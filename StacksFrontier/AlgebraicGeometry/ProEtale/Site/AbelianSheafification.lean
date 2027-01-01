module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Equivalence
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

/-!
# Sheafification of abelian presheaves on the small pro-étale site

Presheaves of abelian groups on the small pro-étale site of a scheme admit sheafification: the
site is essentially small in any universe containing its objects, so the sheafification
adjunction exists there and is left exact.

## Main results

* `AlgebraicGeometry.ProEtale.hasSheafify_proetale_addCommGrpCat`: abelian presheaves on the
  small pro-étale site can be sheafified, with values in any universe containing its objects.
* `AlgebraicGeometry.ProEtale.hasSheafify_proetale`: the same with values in `max (u + 1) v`.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.ProEtale

/-- Presheaves of abelian groups on the small pro-étale site admit sheafification. -/
theorem hasSheafify_proetale (X : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology X) AddCommGrpCat.{max (u + 1) v} :=
  hasSheafifyEssentiallySmallSite _ _

/-- Presheaves of abelian groups on the small pro-étale site admit sheafification in every
universe containing the objects of the site: the site is essentially small there. The value
universe is the one of the goal, so instance search never meets a constraint `w =?= max (u + 1) ?v`
that the universe unifier cannot solve.

Not an instance: instance search takes sheafification from Mathlib's plus construction
(`CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover`)
where it applies, and it does not reach this coefficient universe here: above the universe of the
site it needs the forgetful functor of `AddCommGrpCat` to preserve filtered colimits of a smaller
size, which Mathlib does not provide. Use this theorem explicitly, with its universes written. -/
theorem hasSheafify_proetale_addCommGrpCat (X : Scheme.{u}) [UnivLE.{u + 1, w}] :
    HasSheafify (Scheme.ProEt.topology X) AddCommGrpCat.{w} :=
  have : UnivLE.{u, w} := @UnivLE.trans.{u, u + 1, w} UnivLE.succ.{u, u} ‹_›
  Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat (Scheme.ProEt.topology X)

end AlgebraicGeometry.ProEtale

end
