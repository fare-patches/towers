{-
  When we stack two layers, how much work may the middle computation
  do between their safe points? We can set separate limits for
  observation and realization.

  For example, allow two bytecode instructions to finish a statement
  before reporting the source state, and three to reach a safe point
  where the machine can resume. Skew.BoundedTrips shows how
  both allowances enter the cost of translating a transition.

  Two observations and the transition between them (the slack)
  form an object of the comma category. Testing the slack tells us
  which objects to keep. We keep all morphisms between those
  objects, so we get a full subcategory. Likewise for realizations.

  We compose the commuting squares, not their slack. Each square
  describes how both observations advance from one pair of safe
  points to the next. When we compose two squares, the shared slack
  becomes an internal edge. The initial and final slack transitions still meet
  their budgets, even though two instructions followed by two more
  could exceed a budget of two.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Towers.Implementation
open import Towers.Test
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Pair

open JourneyPair

-- Leave through U then L. Return through L then U. Each point
-- includes the middle transition and evidence that it fits its budget.
module Budgeted {ℓ} {A M C : Computation {ℓ}}
                (U : JourneyPair A M) (L : JourneyPair M C)
                (observationSlack realizationSlack : Test M) where
  composite : JourneyPair A C
  composite .going = restrictedCommaCompose (going U) (going L) realizationSlack
  composite .coming = restrictedCommaCompose (coming L) (coming U) observationSlack
