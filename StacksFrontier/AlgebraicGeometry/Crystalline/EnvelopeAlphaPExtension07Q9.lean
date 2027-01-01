module

public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeAlphaPExtension07Q9.AlphaPPresentation
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeAlphaPExtension07Q9.CompletedEnvelopeEquiv
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeAlphaPExtension07Q9.UncompletedEnvelopeEquiv

/-!
# The envelope of an `α_p`-extension

This file re-exports the identification of the (completed) divided power envelope of an
`α_p`-extension used in the proof of [Stacks, Lemma 60.25.4, Tag 07Q9], split into the parts
below.
-/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance high]
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
