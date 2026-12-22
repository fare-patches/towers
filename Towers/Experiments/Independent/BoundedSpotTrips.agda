{-
  When we ask to switch straight back, how much work can the
  switch itself cause? We bound the extra work away and the
  corresponding transition at home separately.

  Realize a source state and immediately observe it. Executing
  one machine instruction to reach a safe point might commit an
  entire transaction. In the other direction, observe and immediately
  resume. Restoring registers may take many machine instructions
  while the source computation does nothing.

  BoundedSpotTrip asks for one way back within both bounds.
  BoundedSpotTrips asks for this in each direction. If both input
  tests admit the identity, trips→spotTrips specializes BoundedTrips
  to these two requests. An aligned implementation can simply reuse
  the departure witness when both bounds admit doing nothing.

  Stacking two layers can break the same bounds. Even an immediate
  return must account for the slack already stored at departure.
  See Counterexamples.IdentityLayer for two identity layers.
-}
module Towers.Experiments.Independent.BoundedSpotTrips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Crossability using (Departures)
open import Towers.Implementation
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Independent.BoundedTrips using (BoundedReturnability; BoundedTrips; TripBudget; BoundsTranslations)
open import Towers.Skew.Totality
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.SpotTrip
open import Towers.Skew.Slack using (identitySlack)

open JourneyPair

module _ {ℓ} {Home Away : Computation {ℓ}} (I : JourneyPair Home Away) where
  open SkewView I

  -- S tests the extra transition d away. Q tests the transition h
  -- at home that accounts for d. There is no input budget here
  -- because the caller requests no intervening work.
  BoundedSpotTripAt : TransitionCorrespondence I → Test Home → Test Away → Going.ob → Type ℓ
  BoundedSpotTripAt rel Q S = SpotTripAt I (withShortTranslation I rel Q) S

  BoundedSpotTrip : TransitionCorrespondence I → Test Home → Test Away → Type ℓ
  BoundedSpotTrip rel Q S = SpotTrip I (withShortTranslation I rel Q) S

  -- An immediate request to switch back is the case f = identity.
  spotTripFromBoundedReturnability :
    {rel : TransitionCorrespondence I} {P S : Test Away} {Q : Test Home} →
    (∀ {x} → P (Category.id Away {x})) → BoundedReturnability I rel P Q S →
    BoundedSpotTrip rel Q S
  spotTripFromBoundedReturnability {rel} {S = S} {Q} ids travel x =
    spotTripFromTrip I {withShortTranslation I rel Q} {S} x (travel x (Category.id Away) ids)

  -- Alternatively, assume every allowed recovery has only short
  -- translations. Returnability supplies one for the identity request.
  spotTripFromTranslationBound : {rel : TransitionCorrespondence I} {Q : Test Home} {S : Test Away} →
    Returnability I rel S → BoundsTranslations I rel S Q →
    BoundedSpotTrip rel Q S
  spotTripFromTranslationBound {rel} {Q} {S} report bound x =
    let y , d , sd , h , e = spotTripFromReturnability I {rel} {S} report x
    in y , d , sd , h , bound x y h d e sd , e

  -- We may have to advance at home before we can even leave.
  -- P limits that prefix p, Q limits the change h due to the switch,
  -- and join shows that p followed by h fits the overall bound T.
  spotTripAfterPrefix :
    {rel : TransitionCorrespondence I} {P Q T : Test Home} {S : Test Away} →
    ComposableTests {C = Home} P Q T →
    {a : Category.ob Home} (start : Departures (going I) P a) →
    BoundedSpotTrip rel Q S →
    Σ[ result ∈ BoundedSpotTripAt rel Q S (start .fst) ]
      let _ , p , _ = start
          _ , _ , _ , h , _ = result
      in T (p ⋆⟨ Home ⟩ h)
  spotTripAfterPrefix join (x , p , sp) report with report x
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  -- Each direction takes its home budget first. On the way back
  -- up we recover in C and report in A. Down exchanges the roles.
  BoundedSpotTrips : TransitionCorrespondence I →
    TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Test C → Test A → Type ℓ
  BoundedSpotTrips up down reportA recoverC reportC recoverA =
    BoundedSpotTrip I up reportA recoverC ×
    BoundedSpotTrip (reverseSkew I) down reportC recoverA

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = Journey I

  -- Both directions can immediately reuse the given representative.
  alignedBoundedSpotTrip : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    BoundedSpotTrip (aligned I) (alignedCorrespondence I) P S
  alignedBoundedSpotTrip P S idsA idsC x = x , Category.id C , idsC ,
    Category.id A , idsA , V.B.id , Functor.F-id V.awayLeg , Functor.F-id V.homeLeg

  -- An aligned implementation can also leave Away untouched.
  alignedStrongSpotTrip : (Q : Test A) → (∀ {x} → Q (Category.id A {x})) →
    StrongSpotTrip (aligned I) (alignedCorrespondence I) Q
  alignedStrongSpotTrip Q ids =
    alignedBoundedSpotTrip Q (identitySlack C) ids (refl , refl)

open TripBudget

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C)
         (up : TransitionCorrespondence I)
         (down : TransitionCorrespondence (reverseSkew I))
         (a : TripBudget A) (c : TripBudget C) where
  -- Each direction keeps its own output and recovery bounds.
  -- Only the input tests disappear once we supply the identities.
  trips→spotTrips : (∀ {x} → a .input (Category.id A {x})) →
    (∀ {x} → c .input (Category.id C {x})) →
    BoundedTrips I up down a c →
    BoundedSpotTrips I up down
      (a .output) (c .recovery) (c .output) (a .recovery)
  trips→spotTrips idsA idsC (goUp , goDown) =
    spotTripFromBoundedReturnability I {up} {c .input} {c .recovery} {a .output} idsC goUp ,
    spotTripFromBoundedReturnability (reverseSkew I) {down} {a .input} {a .recovery}
      {c .output} idsA goDown
