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

  HaltedSoundness and HaltedPreservation agree by definition too.
  Both use the same safe points, regardless of the direction of crossing.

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
fromStraight I .SkewImplementation.bridge = I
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
    -- Transport the empty run from x along the identification of y with x.
    idle : ∀ {x y} (p : y ≡ x) → Type ℓ
    idle {x} p = singlP (λ i → C [ x , p (~ i) ]) (Category.id C)
    -- Group the point and its identification with c together.
    obs : ∀ c → Type ℓ
    obs c = Σ[ w ∈ (Σ[ o ∈ O.ob ] O.concreteState o ≡ c) ] idle (w .snd)

  -- If c determines its observation point, it also determines the
  -- entire observation when only the empty run is allowed.
  uniqueImmediateObservation : isEmbedding O.concreteState → UniqueNextObservation S (noSlack C)
  -- In obs c the embedding makes the first choice unique.
  -- Transport of the identity makes the remaining pair unique.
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
  -- Attach the empty run to each point over c. Forgetting the run
  -- recovers that point, so uniqueness passes back to the points.
  uniqueImmediateObservation→embedding unique = hasPropFibers→isEmbedding λ c →
    isPropRetract {A = fiber O.concreteState c} {B = NextObservation S (noSlack C) c}
      (λ { (o , p) → o , _ , p , λ i → transport-filler
        (λ j → C [ c , p (~ j) ]) (Category.id C) (~ i) })
      (λ { (o , _ , p , _) → o , p }) (λ _ → refl) (unique c)

-- When R and O both use all of B, these definitions agree directly.
module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  -- The same concrete runs can be observed within S.
  straightObservability : (S : Test C) →
    Straight.Observability I S ≃ Observability (fromStraight I) S
  -- Both trips depart and return anywhere in B.
  straightObservability S = idEquiv _

  -- The same abstract requests can be realized within S.
  straightRealizability : (S : Test A) →
    Straight.Realizability I S ≃ Realizability (fromStraight I) S
  -- Exchanging the legs leaves both sets of endpoints unchanged.
  straightRealizability S = idEquiv _

  -- Existence of a lift carries over in both directions.
  straightWeakInterpretability : Straight.WeakInterpretability I ≃ WeakInterpretability (fromStraight I)
  -- The two propositions quantify over the same bridge states.
  straightWeakInterpretability = idEquiv _

  -- A chosen explanation still works for each concrete run.
  straightSplitWeakInterpretability : Straight.SplitWeakInterpretability I ≃ SplitWeakInterpretability (fromStraight I)
  -- The lift has exactly the same type in both views.
  straightSplitWeakInterpretability = idEquiv _

  -- Agreement on the abstract transition carries over.
  straightInterpretability : Straight.Interpretability I ≃ Interpretability (fromStraight I)
  -- Both views compare the same abstract images of lifts.
  straightInterpretability = idEquiv _

  -- We also retain the chosen bridge run explaining that meaning.
  straightSplitInterpretability : Straight.SplitInterpretability I ≃ SplitInterpretability (fromStraight I)
  -- Neither the choice nor the agreement proof needs converting.
  straightSplitInterpretability = idEquiv _

  -- A unique lift stays unique in either view.
  straightFaithfulInterpretability : Straight.FaithfulInterpretability I ≃ FaithfulInterpretability (fromStraight I)
  -- Both views ask for uniqueness in the same fiber.
  straightFaithfulInterpretability = idEquiv _

  -- In a straight implementation every bridge state is an observation
  -- point, and noSlack allows only the identity transition.
  straightStrongInterpretability : Straight.StrongInterpretability I ≃
    StrongInterpretability (fromStraight I) (noSlack C)
  -- Exchange the embedding for uniqueness of immediate observations
  -- using the two implications above. Keep the unique lifts.
  straightStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding (isPropΠ λ _ → isPropIsProp)
      (uniqueImmediateObservation (fromStraight I)) (uniqueImmediateObservation→embedding (fromStraight I)))
    (idEquiv _)

-- The identity implementation remains strong with no slack.
strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (fromStraight (idImpl C)) (noSlack C)
-- Transfer the straight identity result through the equivalence.
strongInterpretabilityId C = equivFun (straightStrongInterpretability (idImpl C))
  (Straight.strongInterpretabilityId {A = C})
