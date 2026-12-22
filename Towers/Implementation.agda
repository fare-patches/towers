{-
  A computation is a category whose objects are states and whose
  morphisms are transitions between those states.

  An implementation of A in C is a span A ← B → C. We call B the
  bridge between the abstract computation A and the concrete
  computation C. Its two functors are φ (abstractLeg) and j (concreteLeg).

  Each object x of B relates a concrete state j(x) to an abstract
  state φ(x). Each morphism t of B relates a concrete effect j(t)
  to its abstract interpretation φ(t).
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
