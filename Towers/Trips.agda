{-
  Given how we left home and what we did while away, can we
  return? We choose a safe point within the budget for extra work.
  The transition we bring home must account for the whole trip.

  A service streams a reply. Reaching a safe point flushes the
  last chunk. Only the flush has to fit the budget, but the client
  received the whole reply. Our observation must include every chunk.

  By default we leave the abstract computation by realization and
  return by observation. Start on the concrete side instead and we
  return by realization. Any extra abstract work needed to reach
  a safe point must then be realized too.

  The spans out and back may be independent (skew) or the same
  span in opposite directions (aligned).
-}
module Towers.Trips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test

module Along {ℓ} {Home Away : Computation {ℓ}}
             (out : Implementation Home Away) (back : Implementation Away Home) where
  open Crossings out back

  -- We left by x and return by y. What counts as evidence that h
  -- at home accounts for f away? Both crossings fix states on both
  -- sides, even when those states alone would not identify x or y.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (x : Going.ob) (y : Coming.ob) →
    Home [ Going.homeState x , Coming.homeState y ] →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ

  -- Fix both crossings. Bring home a transition h and the evidence
  -- required by rel that h accounts for the transition f away.
  -- Saving h records the abstract effect. Saving the whole answer
  -- also retains how we accounted for it. A sequence of saved answers
  -- forms a history when the witnesses match and the evidence composes.
  Answer : TransitionCorrespondence → (x : Going.ob) (y : Coming.ob) →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ
  Answer rel x y f = Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ]
    rel x y h f

  -- We stopped at z. Choose a return witness y and an extra
  -- transition k that passes the simplicity test S.
  Recovery : Test Away → Category.ob Away → Type ℓ
  Recovery S z = Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k

  -- The caller supplies the departure x and the transition f to z.
  -- A Trip chooses the return y and the extra work k to get there.
  -- Only k must pass S. The answer accounts for f followed by k.
  Trip : TransitionCorrespondence → Test Away →
    (x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] → Type ℓ
  Trip rel S x {z} f =
    Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k ×
    Answer rel x y (f ⋆⟨ Away ⟩ k)

  -- We must be able to complete every request. We need an answer
  -- only for the return we choose, even if several are possible.
  Returnability : TransitionCorrespondence → Test Away → Type ℓ
  Returnability rel S =
    (x : Going.ob) {z : Category.ob Away} (f : Away [ Going.awayState x , z ]) →
    Trip rel S x f

  -- From any state reachable since departure we can get to a return
  -- safe point. Staying put suffices when S admits the identity there.
  SafePointReachability : Test Away → Type ℓ
  SafePointReachability S = (x : Going.ob) {z : Category.ob Away} →
    Away [ Going.awayState x , z ] → Recovery S z

  module _ {rel : TransitionCorrespondence} {S : Test Away} where
    -- A trip already tells us how to reach a safe point. Keep y, k
    -- and the proof sk that k fits the budget. Drop the answer.
    returnability→safePointReachability : Returnability rel S → SafePointReachability S
    returnability→safePointReachability travel x f with travel x f
    ... | y , k , sk , _ = y , k , sk

    -- For the converse, translate must supply an answer with evidence
    -- for any given pair of crossings. Apply it to the chosen return.
    -- We need no uniqueness of answers.
    -- The caller supplies a choice for every interval. Mere existence
    -- cannot in general furnish the evidence required by Trip. Choices
    -- made independently need not preserve a previously announced prefix
    -- of an execution (Golab2011).
    safePointReachability→returnability :
      (∀ x y f → Answer rel x y f) → SafePointReachability S → Returnability rel S
    safePointReachability→returnability translate reach x f with reach x f
    ... | y , k , sk = y , k , sk , translate x y (f ⋆⟨ Away ⟩ k)

    -- What if we know only that the destination admits a return
    -- witness? If the state determines that witness, we can recover it.
    returnAtSafePoint : isEmbedding Coming.awayState →
      (∀ x y f → Answer rel x y f) →
      ((x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] →
        Σ[ c ∈ Category.ob Away ] Σ[ k ∈ Away [ z , c ] ] S k ×
          PT.∥ Coming.AwayWitness c ∥₁) →
      Returnability rel S
    returnAtSafePoint emb translate stop =
      safePointReachability→returnability translate λ x {z} f →
        let c , k , sk , exists = stop x f
            y , p = PT.rec (isEmbedding→hasPropFibers emb c) (λ w → w) exists
        in y , subst (λ b → Σ[ d ∈ Away [ z , b ] ] S d) (sym p) (k , sk)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away) where
  open View I
  -- With one shared span, a transition g between witnesses tells us
  -- both what happened away and what to bring home.
  alignedCorrespondence : Along.TransitionCorrespondence I (converseSpan I)
  alignedCorrespondence x y h f = Σ[ g ∈ W [ x , y ] ]
    (awayTransition g ≡ f) × (homeTransition g ≡ h)
