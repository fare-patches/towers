{-
  A kernel may preempt a thread after any run from a valid start.
  If it keeps the realization point and can account for that run,
  ObservationReachability suffices to find a place to cross.

  Without that history, TotalObservationReachability
  accepts every state in the concrete computation, even one no thread
  could reach. The corresponding question for realization is whether
  we can start from any abstract state.

  For a straight implementation I, use fromStraight I.
-}
module Towers.Appendix.Totality where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Towers.Test using (Test)
open import Towers.Crossability using (Departures)
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

-- Choose a departure point and an admissible way to reach it.
TotalCrossability : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  Journey Home Away → Test Home → Type ℓ
TotalCrossability J S = ∀ a → Departures J S a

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

  -- Every concrete state must be covered. Only intermediate states
  -- actually reported by L need an observation above. The extra
  -- work above stays in the composite crossing point.
  totalObservationReachabilityFrom : {S : Test C} →
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    TotalObservationReachability L S →
    TotalObservationReachability stack S
  -- Use the lower report to choose the upper crossing. Store the
  -- upper advance in the point and return the lower continuation.
  totalObservationReachabilityFrom hi lo c with lo c
  ... | oL , f , sf = (oL , hi oL) , f , sf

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
  -- Store the lower advance inside the point. Only the upper
  -- continuation extends the original abstract request.
  totalRealizationReachabilityFrom hi lo a with hi a
  ... | rU , f , sf with lo rU
  ... | rL , d , sd = (rL , rU , d , sd) , f , sf

  -- Two total realization guarantees likewise compose.
  totalRealizationReachabilityCompose : {S : Test A} →
    TotalRealizationReachability U S → TotalRealizationReachability L toRealization →
    TotalRealizationReachability stack S
  -- Apply lower coverage at the intermediate state chosen above.
  totalRealizationReachabilityCompose {S} hi lo =
    totalRealizationReachabilityFrom {S} hi (λ rU → lo (U.R.concreteState rU))
