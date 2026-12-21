{-
  What must we save at the bottom of a tower to recover what
  happened at the top? With canonical interpretability, the
  concrete transition between safe points determines the abstract
  transition, both endpoint witnesses and the evidence relating
  the transitions. No separate record of those choices is needed.

  A reflective computation migrating a running program might use
  an observation witness to locate live variables in registers.
  Strong interpretability takes that witness as input. Canonical
  interpretability lets us dispense with saving it separately.
  We may pay for that saving twice, by maintaining a suitable
  representation as we compute and by reconstructing the witness
  when we reflect.

  A choice of lag, however, can change the answer.
  Suppose a debugger can read a variable now or after the next
  store. If both observations start at the same machine state,
  saving that state alone cannot tell us which one we used.
  Examples.Canonical compares three policies for the same store.
  Canonical.WithLag shows what to retain when the policy permits
  both choices.

  Strong interpretability makes the evidence unique for fixed
  witnesses. Canonical interpretability also requires each concrete
  state to admit at most one realization and at most one observation.
  This says neither that every state is safe nor
  that a final snapshot tells us which transition led to it.

  For an aligned implementation this is equivalent to full embedding
  of the concrete leg. For a skew implementation, checking both legs
  separately misses the transition between the two kinds of witness.
-}
module Towers.Skew.Canonical.Base where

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
open import Towers.Skew.Interpretability using (StrongInterpretability)
open import Towers.Skew.Interpretability.Aligned using (alignedStrongInterpretability)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open DirectionalSkewView I

  -- A concrete state determines at most one witness of each kind.
  -- The two kinds need not give the same abstract state.
  UniqueEndpoints : Type ℓ
  UniqueEndpoints = isEmbedding R.concreteState × isEmbedding O.concreteState

  -- Given those endpoints, rel must determine the abstract transition
  -- and the evidence that it accounts for the concrete transition.
  CanonicalInterpretability : TransitionCorrespondence I → Type ℓ
  CanonicalInterpretability rel = UniqueEndpoints × StrongInterpretability I rel

  canonical→strong : {rel : TransitionCorrespondence I} →
    CanonicalInterpretability rel → StrongInterpretability I rel
  canonical→strong = snd

  -- A separate question used in Composition and WithLag. Can we
  -- recover transitions between two realizations or two observations?
  -- Neither test covers a transition from realization to observation.
  -- See Examples.DisjointSafePoints.
  BothLegsFullEmbeddings : Type ℓ
  BothLegsFullEmbeddings =
    Implementation.CanonicalInterpretability (realize I) ×
    Implementation.CanonicalInterpretability (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- Both endpoint tests now check the same concrete projection.
  alignedCanonicalInterpretability : Implementation.CanonicalInterpretability I ≃
    CanonicalInterpretability (aligned I) (alignedCorrespondence I)
  alignedCanonicalInterpretability = ≃-×
    (propBiimpl→Equiv isPropIsEmbedding
      (isProp× isPropIsEmbedding isPropIsEmbedding) (λ e → e , e) fst)
    (alignedStrongInterpretability I)

  alignedEmbeddings : Implementation.CanonicalInterpretability I →
    BothLegsFullEmbeddings (aligned I)
  alignedEmbeddings emb = emb , emb

canonicalInterpretabilityId : ∀ {ℓ} (C : Computation {ℓ}) →
  CanonicalInterpretability (aligned (idImpl C)) (alignedCorrespondence (idImpl C))
canonicalInterpretabilityId C = equivFun (alignedCanonicalInterpretability (idImpl C))
  (Implementation.canonicalInterpretabilityId {A = C})

embeddingsId : ∀ {ℓ} (C : Computation {ℓ}) → BothLegsFullEmbeddings (aligned (idImpl C))
embeddingsId C = alignedEmbeddings (idImpl C) (Implementation.canonicalInterpretabilityId {A = C})
