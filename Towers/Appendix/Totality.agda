{-
  A kernel may preempt a thread after any run from a valid start.
  If it keeps the realization point and can account for that run,
  ObservationReachability suffices to find a place to cross.

  What if all we have is a machine state? TotalObservationReachability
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
  totalCrossabilityId : (S : Test Home) → (∀ {x} → S (Category.id Home {x})) →
    TotalCrossability (idImpl Home) S
  totalCrossabilityId S ids x = x , Category.id Home , ids

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  TotalObservationReachability = TotalCrossability (observe I)
  TotalRealizationReachability = TotalCrossability (realize I)

  totalObservationReachability→observationReachability : {S : Test C} →
    TotalObservationReachability S → ObservationReachability I S
  totalObservationReachability→observationReachability total _ {z} _ = total z

  totalRealizationReachability→realizationReachability : {S : Test A} →
    TotalRealizationReachability S → RealizationReachability I S
  totalRealizationReachability→realizationReachability total _ {z} _ = total z

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (toObservation toRealization : Test M) where
  open Stack U L toObservation toRealization using (stack)
  private
    module U = SkewImplementation U
    module L = SkewImplementation L

  -- Every machine input must be covered. Only the middle states
  -- actually reported by L need an observation above. The extra
  -- work above stays in the composite crossing point.
  totalObservationReachabilityFrom : {S : Test C} →
    (∀ oL → Departures U.observe toObservation (L.O.abstractState oL)) →
    TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityFrom hi lo c with lo c
  ... | oL , f , sf = (oL , hi oL) , f , sf

  totalObservationReachabilityCompose : {S : Test C} →
    TotalObservationReachability U toObservation → TotalObservationReachability L S →
    TotalObservationReachability stack S
  totalObservationReachabilityCompose {S} hi =
    totalObservationReachabilityFrom {S} (λ oL → hi (L.O.abstractState oL))

  -- Going down, U chooses the middle state. The composite still
  -- lists the lower crossing first, just as it does on the way up.
  totalRealizationReachabilityFrom : {S : Test A} →
    TotalRealizationReachability U S →
    (∀ rU → Departures L.realize toRealization (U.R.concreteState rU)) →
    TotalRealizationReachability stack S
  totalRealizationReachabilityFrom hi lo a with hi a
  ... | rU , f , sf with lo rU
  ... | rL , d , sd = (rL , rU , d , sd) , f , sf

  totalRealizationReachabilityCompose : {S : Test A} →
    TotalRealizationReachability U S → TotalRealizationReachability L toRealization →
    TotalRealizationReachability stack S
  totalRealizationReachabilityCompose {S} hi lo =
    totalRealizationReachabilityFrom {S} hi (λ rU → lo (U.R.concreteState rU))
