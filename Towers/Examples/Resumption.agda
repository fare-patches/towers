{-
  Resuming at the meaning we just observed can require concrete
  work. The first example shows how. The second shows why taking
  an abstract step before choosing a representation is different.

  A concrete computation can set an initialization flag but cannot clear it.
  Observation accepts either value, while the loader always sets
  the flag. If the abstract computation ignores the flag, we can
  resume by setting it without changing the abstract state.

  Now make the flag visible at both levels. Setting it before we
  choose a representation means that an immediate observation
  already reports true. To start at false, resume there first and
  ask for the transition to true afterwards.

  Finally, a one-state computation can emit an event. Every
  transition preserves the state, but only one does nothing.
-}
module Towers.Examples.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; true; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Crossability using (Departures)
open import Towers.Experiments.Independent.Pair
import Towers.Skew.Base as K
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedSpotTrips
open import Towers.Straight.Base
open import Towers.Straight.Realizability using (weaklyRealizableId)
open import Towers.Straight.Return using (returnableId)
open import Towers.Test using (Test; undoable)
open import Towers.Experiments.Independent.SpotTrip
open import Towers.Appendix.Totality using (TotalObservationReachability)
open import Towers.Examples.Fixtures.Return using (Bottom)
open import Towers.Examples.Fixtures.Events using (Silent; Events)

private
  -- The bridge records the flag itself. We can observe either value,
  -- but may only resume with the flag set.
  open K.SkewImplementation
  -- Both flag values denote the same abstract state.
  machine : K.SkewImplementation Silent Bottom
  machine .bridgeSpan .S.Span.apex = Bottom
  machine .bridgeSpan .S.Span.left .Functor.F-ob _ = tt
  machine .bridgeSpan .S.Span.left .Functor.F-hom _ = tt
  machine .bridgeSpan .S.Span.left .Functor.F-id = refl
  machine .bridgeSpan .S.Span.left .Functor.F-seq _ _ = refl
  machine .bridgeSpan .S.Span.right = 𝟙⟨ Bottom ⟩
  machine .RealizationPoint = Unit
  machine .ObservationPoint = Category.ob Bottom
  machine .realizeAt _ = true
  machine .observeAt c = c
  flag = FromBridge.crossings machine

-- Either concrete state can be inspected immediately.
observeNow : TotalObservationReachability machine (λ _ → Unit)
-- Use the current bit and an empty continuation.
observeNow c = c , (λ x → x) , tt

-- Setting the flag is a bridge transition with no abstract effect.
resume : StrongSpotTrip (reverseSkew flag) (FromBridge.reverseCorrespondence machine) (λ _ → Unit)
-- Advance to true while keeping the sole abstract state fixed.
resume c = tt , tt , (refl , refl) , (λ _ → tt) , tt , (λ _ → tt) , refl , refl

-- Reading the initialized flag uses the identity of the bridge.
readBack : StrongSpotTrip flag (FromBridge.correspondence machine) (λ _ → Unit)
-- Use true at both ends of the bridge run.
readBack _ = true , (λ x → x) , (refl , refl) , tt , tt , (λ x → x) , refl , refl

-- An irreversible abstract prefix. The realization sets the flag
-- before reporting it. There is no suffix back to false.
private
  flags = idImpl Bottom
  -- Allow even an irreversible step before crossing.
  anyStep : Test Bottom
  anyStep _ = Unit

  -- Start at false but choose the representative at true.
  setFlag : Departures flags anyStep false
  setFlag = true , (λ _ → tt) , tt

  report = alignedReturnability flags {anyStep}
    (returnableId Bottom anyStep tt)
  check = spotTripFromTranslationBound (aligned flags) {alignedCorrespondence flags} {anyStep}
    {anyStep} report (λ _ _ _ _ _ _ → tt)

-- Reading back after that choice reports the changed abstract flag.
reportsSetFlag : DirectionalSkewView.O.abstractState (aligned flags)
  (check (setFlag .fst) .fst) ≡ true
-- Evaluate the report at the chosen destination.
reportsSetFlag = refl

-- Resume at false and take the irreversible step to true.
resumeSetsFlag :
  let resumeHere = sameStateFromStrong (reverseSkew (aligned flags))
        {alignedCorrespondence (S.converseSpan flags)} {anyStep}
        (alignedStrongSpotTrip (S.converseSpan flags) anyStep tt)
      _ , _ , _ , _ , destination , _ =
        spotTripThenWeakLift (reverseSkew (aligned flags)) {anyStep} resumeHere
          (weaklyRealizableId Bottom) false {true} (λ _ → tt)
  in destination ≡ true
-- The identity layer executes the requested change exactly.
resumeSetsFlag = refl

-- Suppose resuming must emit a notification. In Events, false
-- denotes the event and true the identity. Both end at tt.
private
  notifications = idImpl Events
  layer = aligned notifications
  match = alignedCorrespondence (S.converseSpan notifications)

  -- Require a notification even though the endpoint remains unchanged.
  notify : Test Events
  notify f = f ≡ false

-- We are already back at the original state. No subsequent
-- transition can erase the notification from the run.
notificationNotUndoable : undoable Events {tt} {tt} false → ⊥
-- The event absorbs every suffix.
notificationNotUndoable (g , eq) = true≢false (sym eq)

-- The state is unchanged. An ordinary return can faithfully report
-- the notification if both budgets permit it.
notifyAtSameState : SameStateSpotTrip (reverseSkew layer) notify
-- Use the event itself as the loop at the sole state.
notifyAtSameState o = o , refl , false , refl

-- A return that may report the event can satisfy both tests.
notifyOnReturn : BoundedSpotTrip (reverseSkew layer) match notify notify
-- Take the event in the bridge and on both sides.
notifyOnReturn o = o , false , refl , false , refl , false , refl , refl

-- To resume strongly the same witness transition g would have to
-- be both the abstract identity and the concrete notification.
noSilentNotification : StrongSpotTrip (reverseSkew layer) match notify → ⊥
-- The two projections of g coincide, forcing true to equal false.
noSilentNotification resume with resume tt
... | r , h , (p , q) , d , emitted , g , abstractEq , concreteEq =
  true≢false (sym q ∙ sym abstractEq ∙ concreteEq ∙ emitted)
