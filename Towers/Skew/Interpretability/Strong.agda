{-
  When we resume the machine we keep the realization point r.
  It records the choices we made, including any work we did
  between layers before handing control to the machine.

  Faithful interpretability lets us reconstruct a bridge run from
  r, the machine run and the final observation point o. Strong
  interpretability lets us recover o from the final machine state
  when we know that state admits an observation point.

  Why also require unique observation slack? When we stack layers,
  the composite observation point records the work done in the
  middle computation. If we could read a flag either now or after
  finishing a store, the same machine state could yield two
  composite observation points (Examples.ObservationPolicies).

  Uniqueness alone gives no guarantee that we can reach an
  observation point. See Observability and TotalObservation.
-}
module Towers.Skew.Interpretability.Strong where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ; isPropRetract; isPropΣ)
open import Cubical.Functions.Embedding using
  (isEmbedding; isPropIsEmbedding; isEmbedding→hasPropFibers; isEmbedding→Inj; injEmbedding)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; equivFun; isEquiv; isPropIsEquiv)
open import Cubical.Categories.Category
open import Towers.Test
open import Towers.Skew.Slack
open import Towers.Implementation
import Towers.Interpretability as Ordinary
import Towers.Skew.Base as Skew
open Skew using (SkewImplementation; fromSimple)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I using (R; O)

  -- At most one observation point lies over each machine state.
  UniqueObservationPoints : Type ℓ
  UniqueObservationPoints = isEmbedding O.concreteState

  -- A machine run between these two points determines exactly one
  -- bridge transition. We only ask this of runs from R to O.
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = (r : R.ob) (o : O.ob) →
    isEquiv (SkewImplementation.concreteTransition I
      {SkewImplementation.realizeAt I r} {SkewImplementation.observeAt I o})

  -- The caller supplies r, so we impose no uniqueness test on resumption.
  StrongInterpretability : Test C → Type ℓ
  StrongInterpretability up =
    UniqueObservationPoints × UniqueSlack I up × FaithfulInterpretability

module _ {ℓ} {A C : Computation {ℓ}} (S : SkewImplementation A C) where
  open SkewImplementation S using (O)
  -- With identity slack, keep only the crossing point witness and
  -- the path identifying its concrete state with c. The identity
  -- transported along that path determines the transition and
  -- its evidence together, even if state equality has many proofs.
  private
    idle : ∀ {x y} (p : y ≡ x) → Type ℓ
    idle {x} p = singlP (λ i → C [ x , p (~ i) ]) (Category.id C)
    obs : ∀ c → Type ℓ
    obs c = Σ[ w ∈ (Σ[ o ∈ O.ob ] O.concreteState o ≡ c) ] idle (w .snd)

  uniqueIdentitySlack : UniqueObservationPoints S → UniqueSlack S (identitySlack C)
  uniqueIdentitySlack eo c = isPropRetract
    {A = NextObservation S (identitySlack C) c} {B = obs c}
    (λ (o , f , p , q) → ((o , p) , f , λ i → q (~ i)))
    (λ ((o , p) , f , q) → o , f , p , λ i → q (~ i))
    (λ _ → refl) (isPropΣ (isEmbedding→hasPropFibers eo c) (λ _ → isPropSinglP))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- In a straight implementation every bridge state is an observation
  -- point, and identity slack adds no further choice.
  simpleStrongInterpretability : Ordinary.StrongInterpretability I ≃
    StrongInterpretability (fromSimple I) (identitySlack C)
  simpleStrongInterpretability = propBiimpl→Equiv
    (isProp× isPropIsEmbedding faithful)
    (isProp× isPropIsEmbedding (isProp× (isPropΠ λ _ → isPropIsProp) faithful))
    (λ { (e , ff) → e , uniqueIdentitySlack (fromSimple I) e , ff })
    (λ { (e , _ , ff) → e , ff })
    where
    faithful : isProp (FaithfulInterpretability (fromSimple I))
    faithful = isPropΠ λ _ → isPropΠ λ _ → isPropIsEquiv _

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (fromSimple (idImpl C)) (identitySlack C)
strongInterpretabilityId C = equivFun (simpleStrongInterpretability (idImpl C))
  (Ordinary.strongInterpretabilityId {A = C})

-- Both inclusions are fully faithful by construction. Uniqueness of
-- observation points also makes the inclusion of O a full embedding
-- when bridge states form a set.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  uniqueObservationPoints→fullEmbedding :
    UniqueObservationPoints I → isSet B.ob → Ordinary.FullEmbedding O.include
  uniqueObservationPoints→fullEmbedding unique setB =
    injEmbedding setB (λ {x} {y} q →
      isEmbedding→Inj unique x y (cong concreteState q)) , O.includeFullyFaithful

  strong→fullEmbedding : {up : Test C} →
    StrongInterpretability I up → isSet B.ob → Ordinary.FullEmbedding O.include
  strong→fullEmbedding strong = uniqueObservationPoints→fullEmbedding (strong .fst)
