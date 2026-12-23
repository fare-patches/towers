{-
  When we resume the machine we keep the realization point r.
  It records the choices we made, including any work we did
  between layers before handing control to the machine.

  Faithful interpretability lets us reconstruct a bridge run from
  r, the machine run and the final observation point o. Strong
  interpretability also makes the observation procedure unambiguous.
  Given a machine state, at most one way of advancing to an observation
  point meets the chosen policy.

  For example, a pending store may change the value of a flag.
  We can require the machine to finish the store before reading
  the flag, even if several observations would have been possible
  before the store (Examples.ObservationPolicies).

  Uniqueness alone gives no guarantee that we can reach an
  observation point. See ObservationReachability.
-}
module Towers.Skew.Interpretability.Strong where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isPropΠ; isPropRetract; isPropΣ)
open import Cubical.Functions.Embedding using
  (isEmbedding; isPropIsEmbedding; isEmbedding→hasPropFibers; hasPropFibers→isEmbedding; isEmbedding→Inj; injEmbedding)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; equivFun; isEquiv; idEquiv; fiber)
open import Cubical.Categories.Category
open import Towers.Test
open import Towers.Crossability using (Departures)
open import Towers.Skew.Composition using (module Stack)
open import Towers.Implementation
import Towers.Interpretability as Ordinary
import Towers.Skew.Base as Skew
open Skew using (SkewImplementation; fromSimple)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I using (R; O)

  -- A machine run between these two points determines exactly one
  -- bridge transition. We only ask this of runs from R to O.
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = (r : R.ob) (o : O.ob) →
    isEquiv (SkewImplementation.concreteTransition I
      {SkewImplementation.realizeAt I r} {SkewImplementation.observeAt I o})

  -- From c, choose an observation point, the machine transition
  -- reaching it and evidence that this transition passes the test.
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = Departures (Skew.observe I)

  -- All three must be unique together, including the evidence.
  -- A state with no admissible observation satisfies this condition.
  UniqueNextObservation : Test C → Type ℓ
  UniqueNextObservation up = ∀ c → isProp (NextObservation up c)

  -- The caller supplies r, so we impose no uniqueness test on resumption.
  StrongInterpretability : Test C → Type ℓ
  StrongInterpretability up =
    UniqueNextObservation up × FaithfulInterpretability

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module L = SkewImplementation L
    open Stack U L up down

  -- Group each machine point with its own advance first. Uniqueness
  -- below then fixes the state where we apply uniqueness above.
  uniqueNextObservationCompose : (outerUp : Test C) →
    UniqueNextObservation U up → UniqueNextObservation L outerUp → UniqueNextObservation stack outerUp
  uniqueNextObservationCompose _ hi lo c =
    isPropRetract (λ { ((v , w) , t) → (v , t) , w })
      (λ { ((v , t) , w) → (v , w) , t }) (λ _ → refl)
      (isPropΣ (lo c) λ x → hi (L.O.abstractState (x .fst)))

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

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- In a straight implementation every bridge state is an observation
  -- point, and noSlack allows only the identity transition.
  simpleStrongInterpretability : Ordinary.StrongInterpretability I ≃
    StrongInterpretability (fromSimple I) (noSlack C)
  simpleStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding (isPropΠ λ _ → isPropIsProp)
      (uniqueImmediateObservation (fromSimple I)) (uniqueImmediateObservation→embedding (fromSimple I)))
    (idEquiv _)

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (fromSimple (idImpl C)) (noSlack C)
strongInterpretabilityId C = equivFun (simpleStrongInterpretability (idImpl C))
  (Ordinary.strongInterpretabilityId {A = C})

-- Both inclusions are fully faithful by construction. With immediate
-- observation, strong interpretability also makes O → B a full embedding
-- when bridge states form a set.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  strong→fullEmbedding :
    StrongInterpretability I (noSlack C) → isSet B.ob → Ordinary.FullEmbedding O.include
  strong→fullEmbedding (unique , _) setB =
    injEmbedding setB (λ {x} {y} q →
      isEmbedding→Inj (uniqueImmediateObservation→embedding I unique) x y (cong concreteState q)) ,
    O.includeFullyFaithful
