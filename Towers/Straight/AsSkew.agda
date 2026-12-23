{-
  A straight implementation is a skew implementation in which
  every bridge state serves for both observation and realization.
  At a safe point we can observe and resume at the same bridge
  state. The identity there projects to identities on both sides,
  so inserting this roundtrip leaves the run unchanged.
  See Towers.Appendix.Simulation for a game that uses this ability.

  For any slack budget, straight Observability and Realizability
  each coincide by definition with their skew counterparts.
  Even in a straight implementation, reaching a safe point may
  take extra work. See Towers.Examples.Endpoints.

  The first five grades of Interpretability also agree by definition.
  For StrongInterpretability we prove the equivalence with noSlack.
  At most one immediate observation is possible precisely when
  each machine state has at most one bridge state over it.
-}
module Towers.Straight.AsSkew where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; propBiimpl→Equiv; equivFun; fiber)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΣ; isPropRetract)
open import Cubical.Functions.Embedding using
  (isEmbedding; isPropIsEmbedding; isEmbedding→hasPropFibers; hasPropFibers→isEmbedding)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category; _[_,_])
open import Towers.Straight.Base
open import Towers.Test using (Test)
import Towers.Straight.Observability as Straight
import Towers.Straight.Realizability as Straight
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

module _ {ℓ} {A C : Computation {ℓ}} (S : SkewImplementation A C) where
  open SkewImplementation S using (O)
  -- With no slack, keep only the crossing point witness and
  -- the path identifying its concrete state with c. The identity
  -- transported along that path determines the transition and
  -- its evidence together, even if state equality has many proofs.
  private
    idle : ∀ {x y} (p : y ≡ x) → Type ℓ
    idle {x} p = singlP (λ i → C [ x , p (~ i) ]) (Category.id C)
    obs : ∀ c → Type ℓ
    obs c = Σ[ w ∈ (Σ[ o ∈ O.ob ] O.concreteState o ≡ c) ] idle (w .snd)

  uniqueImmediateObservation : isEmbedding O.concreteState → UniqueNextObservation S (noSlack C)
  uniqueImmediateObservation eo c = isPropRetract
    {A = NextObservation S (noSlack C) c} {B = obs c}
    (λ (o , f , p , q) → ((o , p) , f , λ i → q (~ i)))
    (λ ((o , p) , f , q) → o , f , p , λ i → q (~ i))
    (λ _ → refl) (isPropΣ (isEmbedding→hasPropFibers eo c) (λ _ → isPropSinglP))

  -- With no slack, each observation point over c gives an
  -- admissible observation from c. A policy requiring further work
  -- may instead rule out all immediate observations at c.
  uniqueImmediateObservation→embedding :
    UniqueNextObservation S (noSlack C) → isEmbedding O.concreteState
  uniqueImmediateObservation→embedding unique = hasPropFibers→isEmbedding λ c →
    isPropRetract {A = fiber O.concreteState c} {B = NextObservation S (noSlack C) c}
      (λ { (o , p) → o , _ , p , λ i → transport-filler
        (λ j → C [ c , p (~ j) ]) (Category.id C) (~ i) })
      (λ { (o , _ , p , _) → o , p }) (λ _ → refl) (unique c)

-- When R and O both use all of B, these definitions agree directly.
module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  straightObservability : (S : Test C) →
    Straight.Observability I S ≃ Observability (fromStraight I) S
  straightObservability S = idEquiv _

  straightRealizability : (S : Test A) →
    Straight.Realizability I S ≃ Realizability (fromStraight I) S
  straightRealizability S = idEquiv _

  straightWeakInterpretability : Straight.WeakInterpretability I ≃ WeakInterpretability (fromStraight I)
  straightWeakInterpretability = idEquiv _

  straightSplitWeakInterpretability : Straight.SplitWeakInterpretability I ≃ SplitWeakInterpretability (fromStraight I)
  straightSplitWeakInterpretability = idEquiv _

  straightInterpretability : Straight.Interpretability I ≃ Interpretability (fromStraight I)
  straightInterpretability = idEquiv _

  straightSplitInterpretability : Straight.SplitInterpretability I ≃ SplitInterpretability (fromStraight I)
  straightSplitInterpretability = idEquiv _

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
