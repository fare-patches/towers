{-
  A kernel may preempt a thread after any run from a valid start.
  If it keeps the realization point, it can use fromRealization
  as the test on runs for ObservationReachability.

  If the thread was started elsewhere, ObservationReachabilityFrom
  lets us specify valid starts independently of realization points.
  TotalObservationReachability covers even states no thread could
  reach. Likewise, TotalRealizationReachability lets a JIT take
  over from any abstract state.

  In either direction we can keep the same selection when stacking
  layers. At the boundary we need only cover the intermediate states
  supplied by the first layer we cross.

  For a straight implementation I, use fromStraight I.
-}
module Towers.Appendix.Totality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test using (Test; anyTransition)
open import Towers.Crossability using (Reachability)
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

-- Accept every run, including the empty run at each state.
-- Two runs ending at the same state may lead to different choices.
TotalCrossability : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  Journey Home Away → Test Home → Type ℓ
TotalCrossability {Home = Home} J = Reachability J (anyTransition Home)

module _ {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
         {P S : Test Home} where
  -- Restrict the procedure to selected runs, keeping its choices.
  total→reachability : TotalCrossability J S → Reachability J P S
  total→reachability total f _ = total f tt*

  -- If P admits every empty run, we can ignore how we got to z
  -- and use the answer for the empty run there.
  reachability→total : (∀ {x} → P (Category.id Home {x})) →
    Reachability J P S → TotalCrossability J S
  reachability→total ids reach {z = z} _ _ = reach (Category.id Home {z}) ids

module _ {ℓ} (Home : Computation {ℓ}) where
  -- The identity lets us cross immediately if S admits empty runs.
  totalCrossabilityId : (S : Test Home) → (∀ {x} → S (Category.id Home {x})) →
    TotalCrossability (idImpl Home) S
  -- Cross at the end of the given run.
  totalCrossabilityId S ids {z = z} _ _ = z , Category.id Home , ids

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  TotalObservationReachability = TotalCrossability (observe I)
  TotalRealizationReachability = TotalCrossability (realize I)

  -- A procedure accepting every run works for any selection of runs.
  totalObservationReachability→observationReachability : {P S : Test C} →
    TotalObservationReachability S → ObservationReachability I P S
  totalObservationReachability→observationReachability {P} {S} =
    total→reachability (observe I) {P} {S}

  totalRealizationReachability→realizationReachability : {P S : Test A} →
    TotalRealizationReachability S → RealizationReachability I P S
  totalRealizationReachability→realizationReachability {P} {S} =
    total→reachability (realize I) {P} {S}

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (toObservation toRealization : Test M) where
  open Stack U L toObservation toRealization using (stack)
  private
    module U = SkewImplementation U
    module L = SkewImplementation L

  -- Reach a crossing in the second layer from the state supplied
  -- by the first. Store the intermediate slack in the crossing point.
  -- The caller pays the original outer slack in either direction.
  observeThrough : {S : Test C} {c : Category.ob C} →
    (∀ oL → NextObservation U toObservation (L.O.abstractState oL)) →
    NextObservation L S c → NextObservation stack S c
  observeThrough hi (oL , f , sf) = (oL , hi oL) , f , sf

  realizeThrough : {S : Test A} {a : Category.ob A} →
    NextRealization U S a →
    (∀ rU → NextRealization L toRealization (U.R.concreteState rU)) →
    NextRealization stack S a
  realizeThrough (rU , f , sf) lo with lo rU
  ... | rL , d , sd = (rL , rU , d , sd) , f , sf

  -- P may in particular select runs by their initial state alone.
  observationReachabilityCompose : {P S : Test C} →
    (∀ oL → NextObservation U toObservation (L.O.abstractState oL)) →
    ObservationReachability L P S → ObservationReachability stack P S
  observationReachabilityCompose {S = S} hi lo f p = observeThrough {S} hi (lo f p)

  realizationReachabilityCompose : {P S : Test A} →
    RealizationReachability U P S →
    (∀ rU → NextRealization L toRealization (U.R.concreteState rU)) →
    RealizationReachability stack P S
  realizationReachabilityCompose {S = S} hi lo f p = realizeThrough {S} (hi f p) lo

  -- If L covers every concrete state, so does the whole stack.
  totalObservationReachabilityFrom : {S : Test C} →
    (∀ oL → NextObservation U toObservation (L.O.abstractState oL)) →
    TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityFrom {S} = observationReachabilityCompose {anyTransition C} {S}

  -- Two total observation guarantees give a total guarantee for the stack.
  totalObservationReachabilityCompose : {S : Test C} →
    TotalObservationReachability U toObservation → TotalObservationReachability L S →
    TotalObservationReachability stack S
  -- Specialize upper coverage to the reports the lower layer makes.
  totalObservationReachabilityCompose {S} hi =
    totalObservationReachabilityFrom {S} (λ oL → hi (Category.id M {L.O.abstractState oL}) tt*)

  -- Going down, U chooses the intermediate state. The composite still
  -- lists the lower crossing first, just as it does on the way up.
  totalRealizationReachabilityFrom : {S : Test A} →
    TotalRealizationReachability U S →
    (∀ rU → NextRealization L toRealization (U.R.concreteState rU)) →
    TotalRealizationReachability stack S
  totalRealizationReachabilityFrom {S} = realizationReachabilityCompose {anyTransition A} {S}

  -- Two total realization guarantees likewise compose.
  totalRealizationReachabilityCompose : {S : Test A} →
    TotalRealizationReachability U S → TotalRealizationReachability L toRealization →
    TotalRealizationReachability stack S
  -- Apply lower coverage at the intermediate state chosen above.
  totalRealizationReachabilityCompose {S} hi lo =
    totalRealizationReachabilityFrom {S} hi (λ rU → lo (Category.id M {U.R.concreteState rU}) tt*)
