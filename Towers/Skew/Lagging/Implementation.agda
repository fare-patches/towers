{-
  We add lags to a skew implementation by extending each
  observation and realization witness with a short transition
  from the starting state to the safe point of the original
  witness. We include all such extensions.
  Remarkably, the two computations themselves are unchanged.

  This lets us make every concrete state observable, every
  abstract state realizable, or both, provided we can always
  reach a safe point within the corresponding budget.

  Suppose we can read the new value only after a store.
  Interrupt the assignment just before that store.
  With the lag we can already give the observation
  “finish the store, then read slot 3”.

  For states, Skew.Lagging.Span.totalAfterEquiv establishes
  totality independently in each direction.

  For transitions, we prove here that observability and
  realizability within budget become observability and
  realizability without additional lag outside the witnesses.
  We use the original transition correspondence in each direction
  to account for the work stored in both witnesses. If both
  budgets admit doing nothing, we recover the original guarantees.

  Being able to interrupt anywhere does not guarantee we can
  resume exactly where we stopped. Observation and resumption
  can each incur their own lag. To resume at the interrupted
  instruction, a debugger can simulate the advances while leaving
  the concrete computation untouched. Even then, which parts of
  the predicted transition and resulting state are already
  committed? Unless the remaining choices are immaterial to the
  user, the debugger must distinguish predictions from commitments.
  The theorems here give no such distinction.
-}
module Towers.Skew.Lagging.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Lag using (identityLag)
import Towers.Skew.Lagging.Span as Span
open import Towers.Skew.Trips
open import Towers.Skew.BoundedSpotTrips using (BoundedSpotTrip; spotTripAfterPrefix; alignedBoundedSpotTrip)

open SkewImplementation

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away)
         (P : Test Home) (S : Test Away) where
  -- Going away, we store a short advance at home (tested by P).
  -- Coming home, we store a short advance away (tested by S).
  withLags : SkewImplementation Home Away
  withLags .going = Span.withLag (going I) P
  withLags .coming = Span.withLag (coming I) S

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away)
         (P : Test Home) (S : Test Away) (rel : TransitionCorrespondence I) where
  private lagged = withLags I P S

  -- We advanced by p at home to leave via x. After f away we
  -- advance by k to return via y. Ask the original correspondence
  -- for a transition h accounting for f followed by k. The whole
  -- trip at home is p followed by h. We keep h explicitly because
  -- we cannot in general undo p to recover h from the whole trip.
  correspondenceWithLags : TransitionCorrespondence lagged
  correspondenceWithLags (((_ , x) , p) , _) (((_ , y) , k) , _) whole f =
    Σ[ answer ∈ Answer I rel x y (f ⋆⟨ Away ⟩ k) ]
      (p ⋆⟨ Home ⟩ answer .fst ≡ whole)

  -- Store the recovery k in the return witness at z, where f ended.
  -- The external recovery is now the identity. The original answer
  -- still covers f followed by k.
  storeRecovery : Returnability I rel S →
    Returnability lagged correspondenceWithLags (identityLag Away)
  storeRecovery travel (((_ , x) , p) , _) {z} f with travel x f
  ... | y , k , sk , h , e =
    (((z , y) , k) , sk) , Category.id Away , (refl , refl) ,
    (p ⋆⟨ Home ⟩ h) ,
    (h , subst (λ u → rel x y h (u ⋆⟨ Away ⟩ k)) (sym (Category.⋆IdR Away f)) e) , refl

  -- Start at x without advancing. The paths p and q identify the
  -- external recovery d with doing nothing at z. Move the stored
  -- recovery k and its answer back to z together.
  recoverReturnability : (∀ {z} → P (Category.id Home {z})) →
    Returnability lagged correspondenceWithLags (identityLag Away) →
    Returnability I rel S
  recoverReturnability ids travel x {z} f
    with travel (Span.alreadySafe (going I) P ids x) f
  ... | (((_ , y) , k) , sk) , d , (p , q) , _ , answer , _ =
    let t , st , a = subst (λ (u : Σ[ b ∈ Category.ob Away ] Away [ z , b ]) →
          Σ[ t ∈ Away [ u .fst , SkewView.Coming.awayState I y ] ]
            S t × Answer I rel x y ((f ⋆⟨ Away ⟩ u .snd) ⋆⟨ Away ⟩ t))
          (λ i → p i , q i) (k , sk , answer)
    in y , t , st , subst (λ u → Answer I rel x y (u ⋆⟨ Away ⟩ t))
                           (Category.⋆IdR Away f) a

  -- Switching straight back may already have cost h at home before
  -- we added lags. Budget for p followed by h, even if p is empty.
  -- See Counterexamples.IdentityLayer.laggedCannotStayIdle.
  spotTrip : {Q T : Test Home} → ComposableTests {C = Home} P Q T →
    BoundedSpotTrip I rel Q S →
    BoundedSpotTrip lagged correspondenceWithLags T (identityLag Away)
  spotTrip {Q} {T} join back (((_ , x) , p) , sp)
    with spotTripAfterPrefix I {rel} {P} {Q} {T} {S} join (x , p , sp) back
  ... | (y , k , sk , h , _ , e) , short =
    (((_ , y) , k) , sk) , Category.id Away , (refl , refl) ,
    (p ⋆⟨ Home ⟩ h) , short ,
    (h , subst (rel x y h) (sym (Category.⋆IdL Away k)) e) , refl

-- Exchange both the spans and the budgets to go the other way.
-- The caller supplies the original correspondence in each direction.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
         (P : Test A) (S : Test C) (up : TransitionCorrespondence I)
         (down : TransitionCorrespondence (reverseSkew I)) where
  private skew = withLags I P S

  ExactTrips : Type ℓ
  ExactTrips =
    Observability skew (correspondenceWithLags I P S up) (identityLag C) ×
    Realizability skew (correspondenceWithLags (reverseSkew I) S P down) (identityLag A)

  storeBothRecoveries : Observability I up S × Realizability I down P → ExactTrips
  storeBothRecoveries (obs , real) =
    storeRecovery I P S up obs , storeRecovery (reverseSkew I) S P down real

  recoverBothDirections : (∀ {a} → P (Category.id A {a})) →
    (∀ {c} → S (Category.id C {c})) →
    ExactTrips → Observability I up S × Realizability I down P
  recoverBothDirections idA idC (obs , real) =
    recoverReturnability I P S up idA obs ,
    recoverReturnability (reverseSkew I) S P down idC real

-- An aligned implementation can reuse the departure witness.
-- Its original spot trip costs nothing, so P alone suffices.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away)
         (P : Test Home) (S : Test Away) where
  alignedSpotTripWithLags : (∀ {z} → S (Category.id Away {z})) →
    BoundedSpotTrip (withLags (aligned I) P S)
      (correspondenceWithLags (aligned I) P S (alignedCorrespondence I)) P (identityLag Away)
  alignedSpotTripWithLags ids =
    spotTrip (aligned I) P S (alignedCorrespondence I) {identityLag Home} {P}
      join (alignedBoundedSpotTrip I (identityLag Home) S (refl , refl) ids)
    where
    join : ComposableTests {C = Home} P (identityLag Home) P
    join {y = y} p h sp (e , q) =
      subst (λ (u : Σ[ b ∈ Category.ob Home ] Home [ y , b ]) →
        P (p ⋆⟨ Home ⟩ u .snd)) (λ i → e (~ i) , q (~ i))
        (subst (λ u → P u) (sym (Category.⋆IdR Home p)) sp)
