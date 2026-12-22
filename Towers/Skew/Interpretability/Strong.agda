{-
  What must we save at the bottom of a tower to recover what
  happened at the top? With strong interpretability, the
  concrete transition between safe points determines the abstract
  transition, both endpoint witnesses and the evidence relating
  the transitions. No separate record of those choices is needed.

  A reflective computation migrating a running program might use
  an observation witness to locate live variables in registers.
  Faithful interpretability takes that witness as input. Strong
  interpretability lets us dispense with saving it separately.
  We may pay for that saving twice, by maintaining a suitable
  representation as we compute and by reconstructing the witness
  when we reflect.

  Why require unique slack? Aligned composition matches safe
  points directly. Skew composition records a transition between
  them. Even two identity layers can lose the ability to recover
  their witnesses if a debugger can either read now or finish a
  store first. See Examples.ObservationPolicies.

  Fix the tests for observation and realization. From each concrete
  state there must be at most one admissible way forward to an
  observation and at most one realization from which we could
  have reached that state by admissible slack. Neither need exist.
  This lets us stack layers using the upper layer's
  tests and retain the same guarantee with the lower layer's tests.

  With identity slack, endpoint uniqueness already implies slack
  uniqueness. For an aligned implementation this leaves precisely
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
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Test
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Implementation
import Towers.Interpretability as Ordinary
import Towers.Skew.Crossings as Skew
open import Towers.Skew.Pair
open import Towers.Skew.Trips using (TransitionCorrespondence; alignedCorrespondence)
open import Towers.Skew.Interpretability.ForPair using (FaithfulInterpretability)
open import Towers.Skew.Interpretability.Aligned using (alignedFaithfulInterpretability)

open JourneyPair

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  open DirectionalSkewView I

  -- Interrupt the machine at c. To observe, choose a point o and
  -- advance to it. To reconstruct a realization, find a point r
  -- from which we could have advanced to c. Both runs go forward.
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation up c =
    Σ[ o ∈ O.ob ] Σ[ u ∈ C [ c , O.concreteState o ] ] up u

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

  -- Faithfulness recovers the answer for fixed endpoints. UniqueEndpoints
  -- and UniqueSlack let us recover the crossings when we know they exist.
  -- This differs from preserving a choice as a run grows (Golab2011).
  --
  -- up tests slack before observation, down after realization. With
  -- identitySlack on an aligned span, full embedding already implies
  -- UniqueSlack (alignedStrongInterpretability). Even an identity layer
  -- can lose uniqueness if we may read now or after finishing a store.
  -- See Examples.ObservationPolicies.
  StrongInterpretability : TransitionCorrespondence I → Test C → Test C → Type ℓ
  StrongInterpretability rel up down =
    (UniqueEndpoints × UniqueSlack up down) × FaithfulInterpretability I rel

  -- Once the caller supplies both endpoints, only the lift is needed.
  strong→faithful : {rel : TransitionCorrespondence I} {up down : Test C} →
    StrongInterpretability rel up down → FaithfulInterpretability I rel
  strong→faithful = snd

  -- WithSlack asks whether we can recover
  -- transitions between two realizations or two observations.
  -- Neither test covers a transition from realization to observation.
  -- See Examples.DisjointSafePoints.
  BothLegsFullEmbeddings : Type ℓ
  BothLegsFullEmbeddings =
    Ordinary.StrongInterpretability (realize I) ×
    Ordinary.StrongInterpretability (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} (S : JourneyPair A C) where
  open DirectionalSkewView S
  -- With identity slack, keep only the safe point witness and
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
  alignedStrongInterpretability : Ordinary.StrongInterpretability I ≃
    StrongInterpretability (aligned I) (alignedCorrespondence I) (identitySlack C) (identitySlack C)
  alignedStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding
      (isProp× (isProp× isPropIsEmbedding isPropIsEmbedding)
        (isProp× (isPropΠ λ _ → isPropIsProp) (isPropΠ λ _ → isPropIsProp)))
      (λ e → (e , e) , uniqueIdentitySlack (aligned I) (e , e)) (λ h → h .fst .fst))
    (alignedFaithfulInterpretability I)

  alignedEmbeddings : Ordinary.StrongInterpretability I →
    BothLegsFullEmbeddings (aligned I)
  alignedEmbeddings emb = emb , emb

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
    (identitySlack C) (identitySlack C)
strongInterpretabilityId C = equivFun (alignedStrongInterpretability (idImpl C))
  (Ordinary.strongInterpretabilityId {A = C})

embeddingsId : ∀ {ℓ} (C : Computation {ℓ}) → BothLegsFullEmbeddings (aligned (idImpl C))
embeddingsId C = alignedEmbeddings (idImpl C) (Ordinary.strongInterpretabilityId {A = C})

-- The cospan O → B ← R. Both inclusions keep every history transition
-- between their points. Can two points of the same kind name the same
-- history witness? They would name the same concrete state, so unique
-- endpoints already identify them. A witness can still serve both roles.
module _ {ℓ} {A C : Computation {ℓ}} (I : Skew.SkewImplementation A C) where
  private
    module H = Skew.Marked I

  includePointFullyFaithful : (k : Skew.Kind) →
    Functor.isFullyFaithful (H.At.includePoint k)
  includePointFullyFaithful k = H.At.includeFullyFaithful k

  private
    endpointEmbedding : UniqueEndpoints H.crossings → (k : Skew.Kind) →
      isEmbedding (λ (x : H.Point k) → H.concreteState (H.atPoint k x))
    endpointEmbedding endpoints Skew.realization = endpoints .fst
    endpointEmbedding endpoints Skew.observation = endpoints .snd

  atPointInjective : UniqueEndpoints H.crossings → (k : Skew.Kind) →
    {x y : H.Point k} → H.atPoint k x ≡ H.atPoint k y → x ≡ y
  atPointInjective endpoints k {x} {y} p =
    isEmbedding→Inj {f = λ z → H.concreteState (H.atPoint k z)}
      (endpointEmbedding endpoints k) x y (cong H.concreteState p)

  -- Injectivity recovers an equality. An embedding must also recover
  -- the particular path in B. When B.ob is a set all such paths agree.
  uniqueEndpoints→fullEmbedding : UniqueEndpoints H.crossings → isSet H.B.ob →
    (k : Skew.Kind) → Ordinary.FullEmbedding (H.At.includePoint k)
  uniqueEndpoints→fullEmbedding endpoints setB k =
    injEmbedding {f = H.atPoint k} setB (atPointInjective endpoints k) ,
    includePointFullyFaithful k

  strong→includePointFullEmbedding : {up down : Test C} →
    StrongInterpretability H.crossings H.correspondence up down → isSet H.B.ob →
    (k : Skew.Kind) → Ordinary.FullEmbedding (H.At.includePoint k)
  strong→includePointFullEmbedding strong =
    uniqueEndpoints→fullEmbedding (strong .fst .fst)
