{-
  Interpret a machine transition as bytecode, then as source.
  Each layer may have several lifts. Agreement below fixes the
  bytecode transition, so agreement above fixes the source transition.

  Strong interpretability also composes. A concrete safe point
  determines the lower witness, hence the middle state. That state
  in turn determines the upper witness.
-}
module Towers.Interpretability.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding-∘; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Full; isFullyFaithful→Faithful)
import Cubical.Categories.Span.Relation as R
open import Cubical.Modalities.Family using (propTruncFamily)

open import Towers.Interpretability.Base

module _ {ℓ} where
  private variable
    A M C : Computation {ℓ}

  weakInterpretabilityId : WeakInterpretability (idImpl A)
  weakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId propTruncFamily {A = A}

  weakInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    WeakInterpretability U → WeakInterpretability L → WeakInterpretability (U I⋆ L)
  weakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose propTruncFamily

  interpretabilityId : Interpretability (idImpl A)
  interpretabilityId {A = A} = weakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  interpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    Interpretability U → Interpretability L → Interpretability (U I⋆ L)
  interpretabilityCompose U L (u , a) (l , b) =
    weakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  faithful→ordinary : (I : Implementation A C) →
    FaithfulInterpretability I → Interpretability I
  faithful→ordinary I ff =
    isFullyFaithful→Full {F = concreteLeg} ff ,
    R.faithfulRight→locallyLeftUnique I (isFullyFaithful→Faithful {F = concreteLeg} ff)
    where open Implementation I

  strongInterpretabilityId : StrongInterpretability (idImpl A)
  strongInterpretabilityId .fst x y = idEquiv _ .snd
  strongInterpretabilityId .snd x y = idEquiv _ .snd

  strongInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    StrongInterpretability U → StrongInterpretability L →
    StrongInterpretability (U I⋆ L)
  strongInterpretabilityCompose U L hi lo =
    isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
    R.fullyFaithfulRightCompose U L (hi .snd) (lo .snd)
    where module P = PathPullback (Implementation.concreteLeg U) (Implementation.abstractLeg L)

  strong→faithful : (I : Implementation A C) →
    StrongInterpretability I → FaithfulInterpretability I
  strong→faithful I = snd

  faithfulInterpretabilityId : FaithfulInterpretability (idImpl A)
  faithfulInterpretabilityId x y = idEquiv _ .snd

  faithfulInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    FaithfulInterpretability U → FaithfulInterpretability L → FaithfulInterpretability (U I⋆ L)
  faithfulInterpretabilityCompose = R.fullyFaithfulRightCompose

  observationUnique : (I : Implementation A C) → isEmbedding (Implementation.concreteState I) →
    (c : Category.ob C) → isProp (Implementation.Interpretations I c)
  observationUnique I h = isEmbedding→hasPropFibers h

  embedding→injective : (I : Implementation A C) → isEmbedding (Implementation.concreteState I) → R.LeftUnique I
  embedding→injective I h x y e = cong (Functor.F-ob (Implementation.abstractLeg I))
    (isEmbedding→Inj h x y e)

module _ {ℓ} where
  interpretabilityDecoration : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → Interpretability)
  interpretabilityDecoration .Decoration.id₁ᴰ A = interpretabilityId {A = A}
  interpretabilityDecoration .Decoration.comp₁ᴰ _ _ _ {U} {L} = interpretabilityCompose U L
