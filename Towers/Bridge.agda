{-
  A computation is a category whose objects are states and whose
  morphisms are transitions between those states.

  A bridge between an abstract computation A and a concrete
  computation C is a span A ← B → C. The functors abstractLeg and
  concreteLeg relate the states and transitions of the bridge
  computation B to those of A and C, respectively.
-}
module Towers.Bridge where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Journey public

module _ {ℓ} where
  Bridge : Computation {ℓ} → Computation {ℓ} → Type (ℓ-suc ℓ)
  Bridge = Journey

  -- A full embedding also lets us recover each state known to be in
  -- the image of the functor.
  FullEmbedding : {A C : Computation {ℓ}} → Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  module Bridge {A C : Computation {ℓ}} (I : Bridge A C) where
    -- A realization of a supplies a bridge state over a and thereby
    -- a concrete state. An observation of c supplies a bridge state
    -- over c and thereby an abstract state.
    open Journey I public renaming
      ( homeLeg to abstractLeg; awayLeg to concreteLeg
      ; homeState to abstractState; awayState to concreteState
      ; homeTransition to abstractTransition; awayTransition to concreteTransition
      ; Destinations to Realizations; Origins to Observations )
