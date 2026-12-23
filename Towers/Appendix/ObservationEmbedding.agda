{-
  Observation points already inherit every bridge transition between
  them. The inclusion O → B is therefore fully faithful. Can two
  observation points still name the same bridge state?

  If we can reach one of them by an admissible advance, the same
  advance reaches the other. UniqueNextObservation then identifies
  the two points. To obtain an embedding on objects we also need
  to account for the ways of identifying their bridge states.
  It suffices that each point be usable from somewhere and that
  equality between observed bridge states be a proposition.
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

FullEmbedding : ∀ {ℓ} {A C : Computation {ℓ}} → Functor A C → Type ℓ
FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I

  -- If an advance is admissible for one observation point, it is
  -- admissible for every point at the same machine state. Uniqueness
  -- therefore identifies the points, even when equality has many proofs.
  uniqueNextObservation→injective : {S : Test C} → UniqueNextObservation I S →
    {c : Category.ob C} {o o′ : O.ob} (k : C [ c , O.concreteState o ]) →
    S k → O.concreteState o ≡ O.concreteState o′ → o ≡ o′
  uniqueNextObservation→injective {S} unique {c} {o} {o′} k sk p =
    cong fst (unique c (o , k , sk)
      (o′ , subst (λ z → Σ[ f ∈ C [ c , z ] ] S f) p (k , sk)))

  -- Every observation point must be usable from somewhere. We need
  -- neither immediate observation nor uniqueness of bridge runs.
  -- For an embedding we must also account for equalities in B. It
  -- suffices that these be unique between observed states. See
  -- Examples.ObservationWitnesses for what can go wrong.
  uniqueNextObservation→fullEmbedding : {S : Test C} → UniqueNextObservation I S →
    ((o : O.ob) → Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ c , O.concreteState o ] ] S k) →
    ((o o′ : O.ob) → isProp (observeAt o ≡ observeAt o′)) →
    FullEmbedding O.include
  uniqueNextObservation→fullEmbedding {S} unique usable paths =
    hasPropFibersOfImage→isEmbedding {f = observeAt} point , O.includeFullyFaithful
    where
    point : ∀ o → isProp (fiber observeAt (observeAt o))
    point o (u , p) (v , q) with usable u
    ... | c , k , sk = Σ≡Prop (λ x → paths x o)
      (uniqueNextObservation→injective {S} unique {c} {u} {v} k sk
        (cong concreteState (p ∙ sym q)))

  -- With no slack every point admits its identity transition.
  strong→fullEmbedding :
    StrongInterpretability I (noSlack C) → isSet B.ob → FullEmbedding O.include
  strong→fullEmbedding (unique , _) setB =
    uniqueNextObservation→fullEmbedding {noSlack C} unique
      (λ o → O.concreteState o , Category.id C , refl , refl)
      (λ o o′ → setB (observeAt o) (observeAt o′))
