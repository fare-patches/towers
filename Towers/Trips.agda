{-
  After doing some work away from home, can we reach a safe point
  and bring home an account of everything we did? The return may
  use the departure span in reverse or a different span altogether.

  A service streams a reply. Reaching a safe point flushes the last
  chunk. The client received that chunk too, so the answer must cover
  both the original work and the flush. In the other direction, if
  the abstract computation advances before we can resume, the
  concrete computation must implement that advance too.

  Returnability lets us choose where to return. SafePointReachability
  asks only for a way to get there. Neither asks us to translate
  transitions to every possible return witness.
-}
module Towers.Trips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
import Cubical.HITs.PropositionalTruncation as PT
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
  Answer : TransitionCorrespondence → (x : Going.ob) (y : Coming.ob) →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ
  Answer rel x y f = Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ]
    rel x y h f

  -- We stopped at z. Choose a return witness y and an extra
  -- transition k that passes the simplicity test S.
  Recovery : Test Away → Category.ob Away → Type ℓ
  Recovery S z = Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k

  -- Only k must pass S. The answer accounts for f followed by k.
  Trip : TransitionCorrespondence → Test Away →
    (x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] → Type ℓ
  Trip rel S x {z} f =
    Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k ×
    Answer rel x y (f ⋆⟨ Away ⟩ k)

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
    returnability→safePointReachability : Returnability rel S → SafePointReachability S
    returnability→safePointReachability travel x f with travel x f
    ... | y , k , sk , _ = y , k , sk

    -- Conversely, if we can translate between any fixed crossings,
    -- use that ability just once, at the return witness we reached.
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
