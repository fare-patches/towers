{-
  Full faithfulness gives a unique lift, so we can choose it.
  From a chosen lift and agreement we can forget either the choice
  or the agreement. Forgetting both leaves weak interpretability.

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
open import Cubical.Foundations.Equiv using (idEquiv; equiv-proof)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding-∘; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Faithful)
import Cubical.Categories.Span.Relation as R
open import Cubical.Modalities.Family using (propTruncFamily; identityFamily)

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

  -- For the split variants, composing the two choices supplies a lift
  -- through both layers. The same agreement proof works as above.
  splitWeakInterpretabilityId : SplitWeakInterpretability (idImpl A)
  splitWeakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId identityFamily {A = A}

  splitWeakInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    SplitWeakInterpretability U → SplitWeakInterpretability L →
    SplitWeakInterpretability (U I⋆ L)
  splitWeakInterpretabilityCompose = R.TotalityLaws.locallyRightTotalCompose identityFamily

  splitInterpretabilityId : SplitInterpretability (idImpl A)
  splitInterpretabilityId {A = A} = splitWeakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  splitInterpretabilityCompose : (U : Implementation A M) (L : Implementation M C) →
    SplitInterpretability U → SplitInterpretability L → SplitInterpretability (U I⋆ L)
  splitInterpretabilityCompose U L (u , a) (l , b) =
    splitWeakInterpretabilityCompose U L u l , R.locallyLeftUniqueCompose U L a b

  module _ (I : Implementation A C) where
    open Implementation I

    -- Keep the choice or keep the agreement.
    split→splitWeak : SplitInterpretability I → SplitWeakInterpretability I
    split→splitWeak = fst

    splitWeak→weak : SplitWeakInterpretability I → WeakInterpretability I
    splitWeak→weak choose x y f = ∣ choose x y f ∣₁

    split→ordinary : SplitInterpretability I → Interpretability I
    split→ordinary (choose , agree) = splitWeak→weak choose , agree

    ordinary→weak : Interpretability I → WeakInterpretability I
    ordinary→weak = fst

    -- Each fiber of the concrete transition map is contractible.
    -- Its center is the lift we choose. Faithfulness gives agreement.
    faithful→split : FaithfulInterpretability I → SplitInterpretability I
    faithful→split ff .fst x y f = ff x y .equiv-proof f .fst
    faithful→split ff .snd =
      R.faithfulRight→locallyLeftUnique I (isFullyFaithful→Faithful {F = concreteLeg} ff)

    faithful→ordinary : FaithfulInterpretability I → Interpretability I
    faithful→ordinary ff = split→ordinary (faithful→split ff)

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
