{-
  What must we save at the bottom of a tower to recover what
  happened at the top? With strong interpretability, the
  concrete transition between crossing points determines the abstract
  transition, both endpoint witnesses and the evidence relating
  the transitions. No separate record of those choices is needed.

  A reflective computation migrating a running program might use
  an observation witness to locate live variables in registers.
  Faithful interpretability takes that witness as input. Strong
  interpretability lets us dispense with saving it separately.
  We may pay for that saving twice, by maintaining a suitable
  representation as we compute and by reconstructing the witness
  when we reflect.

  Why require unique slack? Even with two identity layers over a
  one-bit flag, observing now and observing after setting the flag
  can yield different answers. See Examples.ObservationPolicies.

  Fix the tests for observation and realization. From each concrete
  state there must be at most one admissible way forward to an
  observation and at most one realization from which we could
  have reached that state by admissible slack. Neither need exist.
  This lets us stack layers using the upper layer's
  tests and retain the same guarantee with the lower layer's tests.

  With identity slack, endpoint uniqueness already implies slack
  uniqueness. For a simple implementation this leaves precisely
  full embedding of the concrete leg.
-}
module Towers.Skew.Interpretability.Strong where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ; isPropRetract; isPropΣ)
open import Cubical.Functions.Embedding using
  (isEmbedding; isPropIsEmbedding; isEmbedding→hasPropFibers; isEmbedding→Inj; injEmbedding)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; equivFun)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Towers.Crossability using (Departures)
open import Towers.Test
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Implementation
import Towers.Interpretability as Ordinary
import Towers.Skew.Base as Skew
open Skew using (SkewImplementation; fromSimple)
open import Cubical.Foundations.Equiv using (isEquiv; idEquiv)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I using (R; O)

  -- Interrupt the machine at c. To observe, choose a point o and
  -- advance to it. To reconstruct a realization, find a point r
  -- from which we could have advanced to c. Both runs go forward.
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = Departures (Skew.observe I)

  PreviousRealization : Test C → Category.ob C → Type ℓ
  PreviousRealization down c =
    Σ[ r ∈ R.ob ] Σ[ d ∈ C [ R.concreteState r , c ] ] down d

  -- Uniqueness includes the transition and the evidence for its budget.
  UniqueSlack : Test C → Test C → Type ℓ
  UniqueSlack up down =
    (∀ c → isProp (NextObservation up c)) × (∀ c → isProp (PreviousRealization down c))

  -- Availability is a separate guarantee. It supplies both choices.
  TotalSlack : Test C → Test C → Type ℓ
  TotalSlack up down = (∀ c → NextObservation up c) × (∀ c → PreviousRealization down c)

  -- A concrete state determines at most one witness of each kind.
  -- The two kinds need not give the same abstract state.
  -- With evidence that the state admits a witness of the requested
  -- kind, we can reconstruct it. This says nothing about availability.
  UniqueEndpoints : Type ℓ
  UniqueEndpoints = isEmbedding R.concreteState × isEmbedding O.concreteState

  -- A machine run between these two points determines exactly one
  -- bridge transition. We only ask this of runs from R to O.
  FaithfulInterpretability : Type ℓ
  FaithfulInterpretability = (r : R.ob) (o : O.ob) →
    isEquiv (SkewImplementation.concreteTransition I
      {SkewImplementation.realizeAt I r} {SkewImplementation.observeAt I o})

  -- A strong interpretation also recovers the two points from their
  -- machine states and makes each allowed slack choice unique.
  StrongInterpretability : Test C → Test C → Type ℓ
  StrongInterpretability up down = (UniqueEndpoints × UniqueSlack up down) × FaithfulInterpretability

module _ {ℓ} {A C : Computation {ℓ}} (S : SkewImplementation A C) where
  open SkewImplementation S using (R; O)
  -- With identity slack, keep only the crossing point witness and
  -- the path identifying its concrete state with c. The identity
  -- transported along that path determines the transition and
  -- its evidence together, even if state equality has many proofs.
  private
    idle : ∀ {x y} (p : y ≡ x) → Type ℓ
    idle {x} p = singlP (λ i → C [ x , p (~ i) ]) (Category.id C)
    obs : ∀ c → Type ℓ
    obs c = Σ[ w ∈ (Σ[ o ∈ O.ob ] O.concreteState o ≡ c) ] idle (w .snd)
    real : ∀ c → Type ℓ
    real c = Σ[ w ∈ (Σ[ r ∈ R.ob ] R.concreteState r ≡ c) ] idle (sym (w .snd))

  uniqueIdentitySlack : UniqueEndpoints S → UniqueSlack S (identitySlack C) (identitySlack C)
  uniqueIdentitySlack (er , eo) .fst c = isPropRetract
    {A = NextObservation S (identitySlack C) c} {B = obs c}
    (λ (o , f , p , q) → ((o , p) , f , λ i → q (~ i)))
    (λ ((o , p) , f , q) → o , f , p , λ i → q (~ i))
    (λ _ → refl) (isPropΣ (isEmbedding→hasPropFibers eo c) (λ _ → isPropSinglP))
  uniqueIdentitySlack (er , eo) .snd c = isPropRetract
    {A = PreviousRealization S (identitySlack C) c} {B = real c}
    (λ (r , f , p , q) → ((r , sym p) , f , λ i → q (~ i)))
    (λ ((r , p) , f , q) → r , f , sym p , λ i → q (~ i))
    (λ _ → refl) (isPropΣ (isEmbedding→hasPropFibers er c) (λ _ → isPropSinglP))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- Both endpoint tests now check the same concrete projection.
  simpleStrongInterpretability : Ordinary.StrongInterpretability I ≃
    StrongInterpretability (fromSimple I) (identitySlack C) (identitySlack C)
  simpleStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding
      (isProp× (isProp× isPropIsEmbedding isPropIsEmbedding)
        (isProp× (isPropΠ λ _ → isPropIsProp) (isPropΠ λ _ → isPropIsProp)))
      (λ e → (e , e) , uniqueIdentitySlack (fromSimple I) (e , e)) (λ h → h .fst .fst))
    (idEquiv _)

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (fromSimple (idImpl C))
    (identitySlack C) (identitySlack C)
strongInterpretabilityId C = equivFun (simpleStrongInterpretability (idImpl C))
  (Ordinary.strongInterpretabilityId {A = C})

-- Both inclusions O → B ← R are fully faithful by construction.
-- If the concrete state determines the crossing point, so does the
-- bridge state. The set hypothesis makes all paths between the same
-- two bridge states agree.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  FullEmbeddings = Ordinary.FullEmbedding R.include × Ordinary.FullEmbedding O.include

  uniqueEndpoints→fullEmbeddings : UniqueEndpoints I → isSet B.ob → FullEmbeddings
  uniqueEndpoints→fullEmbeddings (r , o) setB =
    (embed realizeAt r , R.includeFullyFaithful) ,
    (embed observeAt o , O.includeFullyFaithful)
    where
    embed : {X : Type ℓ} (p : X → B.ob) →
      isEmbedding (λ x → concreteState (p x)) → isEmbedding p
    embed p e = injEmbedding setB
      (λ {x} {y} q → isEmbedding→Inj {f = λ z → concreteState (p z)}
        e x y (cong concreteState q))

  strong→fullEmbeddings : {up down : Test C} →
    StrongInterpretability I up down → isSet B.ob → FullEmbeddings
  strong→fullEmbeddings strong = uniqueEndpoints→fullEmbeddings (strong .fst .fst)
