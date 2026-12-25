{-
  A computation is a category whose objects are states and whose
  morphisms are transitions between those states.

  A concrete state may have several abstract meanings, or none at all.
  Even given the meanings of its endpoints, a concrete transition may
  have several abstract interpretations. A bridge records these
  correspondences.

  A bridge between an abstract computation A and a concrete
  computation C is a span A ← B → C. The functors abstractLeg and
  concreteLeg relate the states and transitions of the bridge
  computation B to those of A and C, respectively.
-}
module Towers.Bridge where

open import Cubical.Foundations.Prelude
open import Towers.Journey public

module _ {ℓ} where
  -- Take the abstract computation as Home and the concrete one as Away.
  -- Changing vocabulary leaves both legs of the span unchanged.
  Bridge : Computation {ℓ} → Computation {ℓ} → Type (ℓ-suc ℓ)
  Bridge = Journey

  module Bridge {A C : Computation {ℓ}} (I : Bridge A C) where
    -- A realization of a supplies a bridge state over a and thereby
    -- a concrete state. An observation of c supplies a bridge state
    -- over c and thereby an abstract state.
    open Journey I public renaming
      ( homeLeg to abstractLeg; awayLeg to concreteLeg
      ; homeState to abstractState; awayState to concreteState
      ; homeTransition to abstractTransition; awayTransition to concreteTransition
      ; Destinations to Realizations; Origins to Observations )
