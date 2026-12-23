{-
  A computation is a category whose objects are states and whose
  morphisms are transitions between those states.

  A simple implementation of A in C is a span A ← B → C,
  where B is a bridge computation and the two legs of the span
  are the functors abstractLeg and concreteLeg relating
  B's states and transitions to those of A and C, respectively.
-}
module Towers.Implementation where

open import Cubical.Foundations.Prelude
import Cubical.Categories.Span.Base as S
open import Towers.Journey public

module _ {ℓ} where
  Implementation : Computation {ℓ} → Computation {ℓ} → Type (ℓ-suc ℓ)
  Implementation = Journey

  private variable
    A M C : Computation {ℓ}

  idImpl : (A : Computation {ℓ}) → Implementation A A
  idImpl = S.idSpan

  -- Stack U : A ← B → M above L : M ← D → C. A state of the
  -- composite pairs a state of B with a state of D that names the
  -- same M-state. A transition pairs two runs that agree on the
  -- entire M-transition, including its effects. This is the pullback
  -- of the two middle legs. See Towers.Straight.Composition for what happens
  -- when the layers can stop at different points.
  _I⋆_ : Implementation A M → Implementation M C → Implementation A C
  _I⋆_ = S.composeSpan

  module Implementation {A C : Computation {ℓ}} (I : Implementation A C) where
    -- A realization of a supplies a bridge state over a and thereby
    -- a concrete state. An observation of c supplies a bridge state
    -- over c and thereby an abstract state.
    open Journey I public renaming
      ( homeLeg to abstractLeg; awayLeg to concreteLeg
      ; homeState to abstractState; awayState to concreteState
      ; homeTransition to abstractTransition; awayTransition to concreteTransition
      ; Destinations to Realizations; Origins to Observations )
