{-
  In an implementation of A by C, a witness w relates an abstract
  state abstractState w to a concrete state concreteState w that
  represents it. A witnessed run projects to abstractTransition
  and concreteTransition via the functors abstractLeg and concreteLeg.

  Stacking implementations matches their states and transitions
  in the middle computation by a path pullback.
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

  _I⋆_ : Implementation A M → Implementation M C → Implementation A C
  _I⋆_ = S.composeSpan

  module Implementation {A C : Computation {ℓ}} (I : Implementation A C) where
    -- Representations a gives the ways to represent abstract state a.
    -- Interpretations c gives the possible meanings of concrete state c.
    open Journey I public renaming
      ( homeLeg to abstractLeg; awayLeg to concreteLeg
      ; homeState to abstractState; awayState to concreteState
      ; homeTransition to abstractTransition; awayTransition to concreteTransition
      ; Destinations to Representations; Origins to Interpretations )
