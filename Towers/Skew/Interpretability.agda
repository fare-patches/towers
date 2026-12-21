{-
  Can a debugger report what happened once it reaches a safe point?
  Interpretability determines the abstract answer. To supply the
  evidence required by a Trip as well, the debugger must choose
  a log. Several logs may work.

  For example, if the debugger finishes an output operation before
  stopping, the report must include any bytes emitted while stopping.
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

  -- Given a way to produce a log, choose an observation
  -- o and an allowed recovery k to reach it. We interpret
  -- the entire transition f followed by k, including any effects of k.
  observeFromRecovery : {rel : TransitionCorrespondence I} {S : Test C} →
    (∀ r o f → Answer I rel r o f) →
    ((r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] →
      Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k) →
    Observability I rel S
  observeFromRecovery choose recover r f with recover r f
  ... | o , k , sk = o , k , sk , choose r o (f ⋆⟨ C ⟩ k)

  -- What if the debugger supplies k and knows its destination c
  -- is observable, but does not supply o? Here we additionally assume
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
