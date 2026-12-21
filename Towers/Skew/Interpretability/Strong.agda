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

  A choice of slack, however, can change the answer.
  Suppose a debugger can read a variable now or after the next
  store. If both observations start at the same machine state,
  saving that state alone cannot tell us which one we used.
  Examples.ObservationPolicies compares three policies for the same store.
  Interpretability.WithSlack shows what to retain when the policy permits
  both choices.

  Faithful interpretability makes the evidence unique for fixed
  witnesses. Strong interpretability also requires each concrete
  state to admit at most one realization and at most one observation.
  This says neither that every state is safe nor
  that a final snapshot tells us which transition led to it.

  For an aligned implementation this is equivalent to full embedding
  of the concrete leg. For a skew implementation, checking both legs
  separately misses the transition between the two kinds of witness.
-}
module Towers.Skew.Interpretability.Strong where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Functions.Embedding using (isEmbedding; isPropIsEmbedding)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; equivFun)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
import Towers.Interpretability as Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips using (TransitionCorrespondence; alignedCorrespondence)
open import Towers.Skew.Interpretability using (FaithfulInterpretability)
open import Towers.Skew.Interpretability.Aligned using (alignedFaithfulInterpretability)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open DirectionalSkewView I

  -- A concrete state determines at most one witness of each kind.
  -- The two kinds need not give the same abstract state.
  UniqueEndpoints : Type ℓ
  UniqueEndpoints = isEmbedding R.concreteState × isEmbedding O.concreteState

  -- Given those endpoints, rel must determine the abstract transition
  -- and the evidence that it accounts for the concrete transition.
  StrongInterpretability : TransitionCorrespondence I → Type ℓ
  StrongInterpretability rel = UniqueEndpoints × FaithfulInterpretability I rel

  strong→faithful : {rel : TransitionCorrespondence I} →
    StrongInterpretability rel → FaithfulInterpretability I rel
  strong→faithful = snd

  -- A separate question used in Composition and WithSlack. Can we
  -- recover transitions between two realizations or two observations?
  -- Neither test covers a transition from realization to observation.
  -- See Examples.DisjointSafePoints.
  BothLegsFullEmbeddings : Type ℓ
  BothLegsFullEmbeddings =
    Implementation.StrongInterpretability (realize I) ×
    Implementation.StrongInterpretability (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- Both endpoint tests now check the same concrete projection.
  alignedStrongInterpretability : Implementation.StrongInterpretability I ≃
    StrongInterpretability (aligned I) (alignedCorrespondence I)
  alignedStrongInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding
      (isProp× isPropIsEmbedding isPropIsEmbedding) (λ e → e , e) fst)
    (alignedFaithfulInterpretability I)

  alignedEmbeddings : Implementation.StrongInterpretability I →
    BothLegsFullEmbeddings (aligned I)
  alignedEmbeddings emb = emb , emb

strongInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  StrongInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
strongInterpretabilityId C = equivFun (alignedStrongInterpretability (idImpl C))
  (Implementation.strongInterpretabilityId {A = C})

embeddingsId : ∀ {ℓ} (C : Computation {ℓ}) → BothLegsFullEmbeddings (aligned (idImpl C))
embeddingsId C = alignedEmbeddings (idImpl C) (Implementation.strongInterpretabilityId {A = C})
