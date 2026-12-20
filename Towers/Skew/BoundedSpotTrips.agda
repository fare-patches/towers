{-
  How much can a spot inspection disturb a computation? We bound
  the work of reaching a safe point away and the change we see at
  home separately. A small recovery can have a large effect.

  Load a source state and ask the debugger to read it back. Finishing
  one machine instruction may commit a whole transaction. Conversely,
  observe the source state and ask to resume. Reloading registers may
  take many instructions without any source change.

  BoundedSpotTrip adds a test on the report to Skew.SpotTrip.
  BoundedSpotTrips asks for both directions independently.
  If the input tests admit doing nothing, trips→spotTrips gives
  both guarantees directly from BoundedTrips. spotTripAfterPrefix
  also charges the work of reaching the starting witness.
-}
module Towers.Skew.BoundedSpotTrips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.BoundedTrips using (BoundedReturnability; BoundedTrips; TripBudget; BoundsTranslations)
open import Towers.Skew.Totality
open import Towers.Skew.Trips
open import Towers.Skew.SpotTrip
open import Towers.Skew.Lag using (identityLag)

open SkewImplementation

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  open SkewView I

  -- Q limits the change at home in A. S limits recovery away in C.
  BoundedSpotTripAt : TransitionCorrespondence I → Test Home → Test Away → Going.ob → Type ℓ
  BoundedSpotTripAt rel Q S = SpotTripAt I (withShortTranslation I rel Q) S

  BoundedSpotTrip : TransitionCorrespondence I → Test Home → Test Away → Type ℓ
  BoundedSpotTrip rel Q S = SpotTrip I (withShortTranslation I rel Q) S

  -- An immediate request to switch back is the case f = identity.
  spotTripFromBoundedReturnability :
    {rel : TransitionCorrespondence I} {P S : Test Away} {Q : Test Home} →
    (∀ {x} → P (Category.id Away {x})) → BoundedReturnability I rel P Q S →
    BoundedSpotTrip rel Q S
  spotTripFromBoundedReturnability {rel} {S = S} {Q} ids travel r =
    spotTripFromTrip I {withShortTranslation I rel Q} {S} r (travel r (Category.id Away) ids)

  -- Ask report about the identity at r. The only work away left
  -- is recovery d, so bound applies directly after removing the identity.
  spotTripFromTranslationBound : {rel : TransitionCorrespondence I} {Q : Test Home} {S : Test Away} →
    Returnability I rel S → BoundsTranslations I rel S Q →
    BoundedSpotTrip rel Q S
  spotTripFromTranslationBound {rel} {Q} {S} report bound r =
    let o , d , sd , h , e = spotTripFromReturnability I {rel} {S} report r
    in o , d , sd , h , bound r o h d e sd , e

  -- p moves the original home state a to the one at departure r.
  -- join must accept p followed by the reported change h under test T.
  spotTripAfterPrefix :
    {rel : TransitionCorrespondence I} {P Q T : Test Home} {S : Test Away} →
    ComposableTests {C = Home} P Q T →
    {a : Category.ob Home} (start : DirectPrefix (going I) P a) →
    BoundedSpotTrip rel Q S →
    Σ[ result ∈ BoundedSpotTripAt rel Q S (start .fst) ]
      let _ , p , _ = start
          _ , _ , _ , h , _ = result
      in T (p ⋆⟨ Home ⟩ h)
  spotTripAfterPrefix join (r , p , sp) report with report r
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Each direction takes its home budget first. On the way back
  -- up we recover in C and report in A. Down exchanges the roles.
  BoundedSpotTrips : TransitionCorrespondence I →
    TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Test C → Test A → Type ℓ
  BoundedSpotTrips up down reportA recoverC reportC recoverA =
    BoundedSpotTrip I up reportA recoverC ×
    BoundedSpotTrip (reverseSkew I) down reportC recoverA

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- Both directions can immediately reuse the given representative.
  alignedBoundedSpotTrip : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    BoundedSpotTrip (aligned I) (alignedCorrespondence I) P S
  alignedBoundedSpotTrip P S idsA idsC x = x , Category.id C , idsC ,
    Category.id A , idsA , V.W.id , Functor.F-id V.awayLeg , Functor.F-id V.homeLeg

  -- An aligned implementation can also leave Away untouched.
  alignedStrongSpotTrip : (Q : Test A) → (∀ {x} → Q (Category.id A {x})) →
    StrongSpotTrip (aligned I) (alignedCorrespondence I) Q
  alignedStrongSpotTrip Q ids =
    alignedBoundedSpotTrip Q (identityLag C) ids (refl , refl)

open TripBudget

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C)
         (up : TransitionCorrespondence I)
         (down : TransitionCorrespondence (reverseSkew I))
         (a : TripBudget A) (c : TripBudget C) where
  -- Switch straight back after realizing or observing. The second
  -- return is precisely resumption, with the same two budgets.
  trips→spotTrips : (∀ {x} → a .input (Category.id A {x})) →
    (∀ {x} → c .input (Category.id C {x})) →
    BoundedTrips I up down a c →
    BoundedSpotTrips I up down
      (a .output) (c .recovery) (c .output) (a .recovery)
  trips→spotTrips idsA idsC (goUp , goDown) =
    spotTripFromBoundedReturnability I {up} {c .input} {c .recovery} {a .output} idsC goUp ,
    spotTripFromBoundedReturnability (reverseSkew I) {down} {a .input} {a .recovery}
      {c .output} idsA goDown
