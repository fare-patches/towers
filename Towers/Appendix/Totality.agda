{-
  A kernel may preempt a thread after any run from a valid start.
  If it keeps the realization point and can account for that run,
  ObservationReachability suffices to find a place to cross.

  If the thread was started elsewhere, ObservationReachabilityFrom
  lets us specify valid starts independently of realization points.
  TotalObservationReachability covers even states no thread could
  reach. Likewise, a loader may accept programs from selected starts
  or from every abstract state.

  In either direction we can keep the same selection when stacking
  layers. At the boundary we need only cover the intermediate states
  supplied by the first layer we cross.

  For a straight implementation I, use fromStraight I.
-}
module Towers.Appendix.Totality where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test using (Test)
open import Towers.Crossability using (Departures; ReachabilityFor)
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

-- Choose a departure point and an admissible way to reach it.
TotalCrossability : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  Journey Home Away → Test Home → Type ℓ
TotalCrossability J S = ∀ a → Departures J S a

-- Covering all states suffices for any choice of runs. Conversely,
-- covering the empty run at each state already gives totality.
module _ {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away)
         {P S : Test Home} where
  total→reachabilityFor : TotalCrossability J S → ReachabilityFor J P S
  total→reachabilityFor total {z = z} _ _ = total z

  reachabilityFor→total : (∀ {x} → P (Category.id Home {x})) →
    ReachabilityFor J P S → TotalCrossability J S
  reachabilityFor→total ids reach a = reach (Category.id Home {a}) ids

module _ {ℓ} (Home : Computation {ℓ}) where
  -- The identity lets us cross immediately if S admits empty runs.
  totalCrossabilityId : (S : Test Home) → (∀ {x} → S (Category.id Home {x})) →
    TotalCrossability (idImpl Home) S
  -- Choose the input itself and the identity at that input.
  totalCrossabilityId S ids x = x , Category.id Home , ids

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Reach an observation point from any concrete state.
  TotalObservationReachability = TotalCrossability (observe I)
  -- Reach a realization point from any abstract state.
  TotalRealizationReachability = TotalCrossability (realize I)

  -- Coverage of every state includes every reachable endpoint.
  totalObservationReachability→observationReachability : {S : Test C} →
    TotalObservationReachability S → ObservationReachability I S
  -- Use only the endpoint z of the supplied concrete run.
  totalObservationReachability→observationReachability total _ {z} _ = total z

  -- Total coverage also suffices on the abstract side.
  totalRealizationReachability→realizationReachability : {S : Test A} →
    TotalRealizationReachability S → RealizationReachability I S
  -- Discard the route to z and apply totality there.
  totalRealizationReachability→realizationReachability total _ {z} _ = total z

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
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    Departures L.observe S c → Departures (observe stack) S c
  observeThrough hi (oL , f , sf) = (oL , hi oL) , f , sf

  realizeThrough : {S : Test A} {a : Category.ob A} →
    Departures U.realize S a →
    (∀ rU → Departures L.realize toRealization (U.R.concreteState rU)) →
    Departures (realize stack) S a
  realizeThrough (rU , f , sf) lo with lo rU
  ... | rL , d , sd = (rL , rU , d , sd) , f , sf

  -- P may in particular select runs by their initial state alone.
  observationReachabilityForCompose : {P S : Test C} →
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    ObservationReachabilityFor L P S → ObservationReachabilityFor stack P S
  observationReachabilityForCompose {S = S} hi lo f p = observeThrough {S} hi (lo f p)

  realizationReachabilityForCompose : {P S : Test A} →
    RealizationReachabilityFor U P S →
    (∀ rU → Departures L.realize toRealization (U.R.concreteState rU)) →
    RealizationReachabilityFor stack P S
  realizationReachabilityForCompose {S = S} hi lo f p = realizeThrough {S} (hi f p) lo

  -- If L covers every concrete state, so does the whole stack.
  totalObservationReachabilityFrom : {S : Test C} →
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityFrom {S} hi lo c = observeThrough {S} hi (lo c)

  -- Two total observation guarantees give a total guarantee for the stack.
  totalObservationReachabilityCompose : {S : Test C} →
    TotalObservationReachability U toObservation → TotalObservationReachability L S →
    TotalObservationReachability stack S
  -- Specialize upper coverage to the reports the lower layer makes.
  totalObservationReachabilityCompose {S} hi =
    totalObservationReachabilityFrom {S} (λ oL → hi (L.O.abstractState oL))

  -- Going down, U chooses the intermediate state. The composite still
  -- lists the lower crossing first, just as it does on the way up.
  totalRealizationReachabilityFrom : {S : Test A} →
    TotalRealizationReachability U S →
    (∀ rU → Departures L.realize toRealization (U.R.concreteState rU)) →
    TotalRealizationReachability stack S
  totalRealizationReachabilityFrom {S} hi lo a = realizeThrough {S} (hi a) lo

  -- Two total realization guarantees likewise compose.
  totalRealizationReachabilityCompose : {S : Test A} →
    TotalRealizationReachability U S → TotalRealizationReachability L toRealization →
    TotalRealizationReachability stack S
  -- Apply lower coverage at the intermediate state chosen above.
  totalRealizationReachabilityCompose {S} hi lo =
    totalRealizationReachabilityFrom {S} hi (λ rU → lo (U.R.concreteState rU))
