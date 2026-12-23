{-
  All six variants of interpretability hold for the identity bridge.

  Strong implies Faithful, which implies Split. Split implies both
  ordinary and SplitWeak, each of which implies Weak.
-}
module Towers.Straight.Interpretability.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv; equiv-proof)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→Inj; isEmbedding→hasPropFibers)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Straight.Base
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Faithful)
import Cubical.Categories.Span.Relation as R
open import Cubical.Modalities.Family using (propTruncFamily; identityFamily)

open import Towers.Straight.Interpretability.Base

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  weakInterpretabilityId : WeakInterpretability (idImpl A)
  weakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId propTruncFamily {A = A}

  interpretabilityId : Interpretability (idImpl A)
  interpretabilityId {A = A} = weakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  splitWeakInterpretabilityId : SplitWeakInterpretability (idImpl A)
  splitWeakInterpretabilityId {A = A} = R.TotalityLaws.locallyRightTotalId identityFamily {A = A}

  splitInterpretabilityId : SplitInterpretability (idImpl A)
  splitInterpretabilityId {A = A} = splitWeakInterpretabilityId {A = A} , R.locallyLeftUniqueId {A = A}

  faithfulInterpretabilityId : FaithfulInterpretability (idImpl A)
  faithfulInterpretabilityId x y = idEquiv _ .snd

  strongInterpretabilityId : StrongInterpretability (idImpl A)
  strongInterpretabilityId .fst x y = idEquiv _ .snd
  strongInterpretabilityId .snd x y = idEquiv _ .snd

  module _ (I : StraightImplementation A C) where
    open Bridge I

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

  strong→faithful : (I : StraightImplementation A C) →
    StrongInterpretability I → FaithfulInterpretability I
  strong→faithful I = snd

  observationUnique : (I : StraightImplementation A C) → isEmbedding (Bridge.concreteState I) →
    (c : Category.ob C) → isProp (Bridge.Observations I c)
  observationUnique I h = isEmbedding→hasPropFibers h

  embedding→injective : (I : StraightImplementation A C) → isEmbedding (Bridge.concreteState I) → R.LeftUnique I
  embedding→injective I h x y e = cong (Functor.F-ob (Bridge.abstractLeg I))
    (isEmbedding→Inj h x y e)
