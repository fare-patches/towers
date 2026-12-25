{-
  Observation points inherit all bridge transitions between
  them. The inclusion O → B is therefore fully faithful.

  UniqueNextObservation also ensures that the concrete state
  determines the observation point, provided that point can
  actually be used.

  We establish sufficient conditions for the inclusion O → B
  to be a full embedding. Examples.ObservationUniqueness.Witnesses shows
  why StrongInterpretability alone does not suffice.
-}
module Towers.Appendix.ObservationEmbedding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.Embedding using (isEmbedding; hasPropFibersOfImage→isEmbedding)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Skew.Base
open import Towers.Skew.Interpretability using (UniqueNextObservation; StrongInterpretability; noSlack)

-- For any two states, F induces equivalences both on the ways
-- of identifying them and on the transitions between them.
FullEmbedding : ∀ {ℓ} {A C : Computation {ℓ}} → Functor A C → Type ℓ
FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- If an advance is admissible for one observation point, it is
  -- admissible for every point at the same concrete state. Uniqueness
  -- therefore identifies the points, even when equality has many proofs.
  uniqueNextObservation→uniqueObservationPoint : {S : Test C} → UniqueNextObservation I S →
    {c : Category.ob C} {o o′ : O.ob} (k : C [ c , O.concreteState o ]) →
    S k → O.concreteState o ≡ O.concreteState o′ → o ≡ o′
  -- Use k twice, transporting its endpoint for o′. Project the
  -- equality of observations to their points.
  uniqueNextObservation→uniqueObservationPoint {S} unique {c} {o} {o′} k sk p =
    cong fst (unique c (o , k , sk)
      (o′ , subst (λ z → Σ[ f ∈ C [ c , z ] ] S f) p (k , sk)))

  -- Every observation point must be usable from somewhere. We need
  -- neither immediate observation nor uniqueness of bridge runs.
  -- For an embedding we must also account for equalities in B. It
  -- suffices that these be unique between observed states. See
  -- Examples.ObservationUniqueness.Witnesses for what can go wrong.
  uniqueNextObservation→fullEmbedding : {S : Test C} → UniqueNextObservation I S →
    ((o : O.ob) → Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ c , O.concreteState o ] ] S k) →
    ((o o′ : O.ob) → isProp (observeAt o ≡ observeAt o′)) →
    FullEmbedding O.include
  -- Full faithfulness is inherited. For the object map it suffices
  -- to check the fibers over states in its image.
  uniqueNextObservation→fullEmbedding {S} unique usable paths =
    hasPropFibersOfImage→isEmbedding {f = observeAt} point , O.includeFullyFaithful
    where
    -- There is at most one way to name the observed bridge state.
    point : ∀ o → isProp (fiber observeAt (observeAt o))
    -- Use the advance to u to identify u and v. The paths hypothesis
    -- then identifies their evidence p and q.
    point o (u , p) (v , q) with usable u
    ... | c , k , sk = Σ≡Prop (λ x → paths x o)
      (uniqueNextObservation→uniqueObservationPoint {S} unique {c} {u} {v} k sk
        (cong concreteState (p ∙ sym q)))

  -- With no slack every point admits its identity transition.
  strong→fullEmbedding :
    StrongInterpretability I (noSlack C) → isSet B.ob → FullEmbedding O.include
  -- Supply the empty run at each point. The set hypothesis gives
  -- the required uniqueness of equalities between observed states.
  strong→fullEmbedding (unique , _) setB =
    uniqueNextObservation→fullEmbedding {noSlack C} unique
      (λ o → O.concreteState o , Category.id C , refl , refl)
      (λ o o′ → setB (observeAt o) (observeAt o′))
