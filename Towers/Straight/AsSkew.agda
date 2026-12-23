{-
  A straight implementation is a skew implementation in which
  every bridge state serves for both observation and realization.
  The first five grades of interpretability then agree by definition.
  With noSlack, observing a machine state means reading it where
  it stands. Uniqueness of that observation is then exactly the
  uniqueness of the bridge state over it.

  We can also start with a skew implementation and ask what follows
  from interpreting its entire bridge. Each lift between fixed
  endpoints still works for a roundtrip from realization to
  observation. For the strong grade we must also ensure that
  distinct observation points cannot name the same bridge state.
-}
module Towers.Straight.AsSkew where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; propBiimpl→Equiv; equivFun)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; isPropIsEmbedding)
open import Cubical.Data.Sigma
open import Towers.Straight.Base
import Towers.Straight.Interpretability as Straight
open import Towers.Skew.Base
open import Towers.Skew.Interpretability

-- Every state of a straight bridge serves both purposes.
fromStraight : ∀ {ℓ} {A C : Computation {ℓ}} → StraightImplementation A C → SkewImplementation A C
fromStraight I .SkewImplementation.bridgeSpan = I
fromStraight I .SkewImplementation.RealizationPoint = Bridge.B.ob I
fromStraight I .SkewImplementation.ObservationPoint = Bridge.B.ob I
fromStraight I .SkewImplementation.realizeAt x = x
fromStraight I .SkewImplementation.observeAt x = x

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- A guarantee for every bridge transition applies in particular from R to O.
  bridgeWeakInterpretability : Straight.WeakInterpretability bridgeSpan → WeakInterpretability I
  bridgeWeakInterpretability ok r o = ok (realizeAt r) (observeAt o)

  bridgeInterpretability : Straight.Interpretability bridgeSpan → Interpretability I
  bridgeInterpretability (exists , agree) = bridgeWeakInterpretability exists ,
    λ {r} {o} → agree {realizeAt r} {observeAt o}

  bridgeSplitWeakInterpretability : Straight.SplitWeakInterpretability bridgeSpan → SplitWeakInterpretability I
  bridgeSplitWeakInterpretability choose r o = choose (realizeAt r) (observeAt o)

  bridgeSplitInterpretability : Straight.SplitInterpretability bridgeSpan → SplitInterpretability I
  bridgeSplitInterpretability (choose , agree) = bridgeSplitWeakInterpretability choose ,
    λ {r} {o} → agree {realizeAt r} {observeAt o}

  bridgeFaithfulInterpretability : Straight.FaithfulInterpretability bridgeSpan → FaithfulInterpretability I
  bridgeFaithfulInterpretability ok r o = ok (realizeAt r) (observeAt o)

  -- Only observation points need unique names. We supply the
  -- realization point even when several lead to the same machine state.
  bridgeStrongInterpretability :
    Straight.StrongInterpretability bridgeSpan → isEmbedding observeAt →
    StrongInterpretability I (noSlack C)
  bridgeStrongInterpretability (emb , ff) o =
    uniqueImmediateObservation I (isEmbedding-∘ {f = concreteState} {h = observeAt} emb o) ,
    bridgeFaithfulInterpretability ff

-- When R and O both use all of B, these definitions agree directly.
module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  straightWeakInterpretability : Straight.WeakInterpretability I ≃ WeakInterpretability (fromStraight I)
  straightWeakInterpretability = idEquiv _

  straightSplitWeakInterpretability : Straight.SplitWeakInterpretability I ≃ SplitWeakInterpretability (fromStraight I)
  straightSplitWeakInterpretability = idEquiv _

  straightSplitInterpretability : Straight.SplitInterpretability I ≃ SplitInterpretability (fromStraight I)
  straightSplitInterpretability = idEquiv _

  straightInterpretability : Straight.Interpretability I ≃ Interpretability (fromStraight I)
  straightInterpretability = idEquiv _

  straightFaithfulInterpretability : Straight.FaithfulInterpretability I ≃ FaithfulInterpretability (fromStraight I)
  straightFaithfulInterpretability = idEquiv _

  -- In a straight implementation every bridge state is an observation
  -- point, and noSlack allows only the identity transition.
  straightStrongInterpretability : Straight.StrongInterpretability I ≃
    StrongInterpretability (fromStraight I) (noSlack C)
  straightStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding (isPropΠ λ _ → isPropIsProp)
      (uniqueImmediateObservation (fromStraight I)) (uniqueImmediateObservation→embedding (fromStraight I)))
    (idEquiv _)

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (fromStraight (idImpl C)) (noSlack C)
strongInterpretabilityId C = equivFun (straightStrongInterpretability (idImpl C))
  (Straight.strongInterpretabilityId {A = C})
