{-
  Users can see what a computation does long before it returns.
  To observe a result at a safe point, we must account for the whole
  transition, including any work needed to reach that point.

  Suppose a service streams a reply to a client. By the time we ask
  for the result, the client has received the first chunk. Reaching
  a safe point flushes the second. The abstract transition must
  account for both chunks, in order, even if the output buffer is
  empty at both ends.

  The recovery lemmas below build Observability from two ingredients.
  We need a way to reach an observation within the recovery budget
  and a way to supply a witnessed interpretation of the whole transition.
  Ordinary interpretability determines the abstract transition but
  leaves open which evidence to supply.
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips
open import Towers.Test
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
open import Towers.Skew.Interpretability.Base public
open import Towers.Skew.Interpretability.Aligned public
open import Towers.Skew.Interpretability.Composition public

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open DirectionalSkewView I

  -- Given a way to interpret transitions with evidence, choose
  -- an observation o and an allowed recovery k to reach it. We interpret
  -- the entire transition f followed by k, including any effects of k.
  observeFromRecovery : {rel : TransitionCorrespondence I} {S : Test C} →
    (∀ r o f → Answer I rel r o f) →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k) →
    Observability I rel S
  observeFromRecovery choose recover r f with recover r f
  ... | o , k , sk = o , k , sk , choose r o (f ⋆⟨ C ⟩ k)

  -- What if we have k and know that its destination c
  -- is observable, but lack o? Here we additionally assume
  -- that c determines o. This lets us recover o from mere existence.
  -- Unique interpretation alone allows several witnesses at c.
  observeAtSafePoint : {rel : TransitionCorrespondence I} {S : Test C} →
    isEmbedding O.concreteState → (∀ r o f → Answer I rel r o f) →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ c ∈ Category.ob C ] Σ[ k ∈ C [ z , c ] ] S k ×
        PT.∥ O.ConcreteWitness c ∥₁) →
    Observability I rel S
  observeAtSafePoint {rel} {S} emb choose stop =
    observeFromRecovery {rel} {S} choose λ r {z} f →
      let c , k , sk , exists = stop r f
          o , p = PT.rec (isEmbedding→hasPropFibers emb c) (λ w → w) exists
      in o , subst (λ b → Σ[ d ∈ C [ z , b ] ] S d) (sym p) (k , sk)
