{-
  Adjacent layers may have no safe point in common. To observe
  a machine state at source level, we may have to advance the
  bytecode computation from a point the machine can report to
  one the source debugger can read. We call this transition slack.

  Resuming may require more slack to reach a point the machine
  can realize. Both transitions go forward, so the two crossings
  need not undo each other.

  A skew implementation therefore has two independent spans,
  each with its own apex, one for observation, the other for realization,
  each with its own witnesses and transition categories, that need not match.
  Neither direction has to be total.
  Skew.Interpretability asks how to interpret the concrete transition
  between a given realization and a given observation. The two spans
  alone do not specify which abstract transitions account for it.

  The simple special case of an aligned implementation
  uses the same relation in both directions.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

-- A departure and a return are independent choices. A machine can
-- resume from one bytecode safe point and report another.
--
-- TODO Find an additional witness that a TransitionCorrespondence
-- agrees with observation O and realization R. See Skew.Trips for
-- the flag example. A common history alone does not rule it out.
record SkewImplementation {ℓ} (Home Away : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    going : Implementation Home Away
    coming : Implementation Away Home

open SkewImplementation

module SkewView {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) =
  Crossings (going I) (coming I)

-- Exchange the crossings. Time still goes forward on both sides.
reverseSkew : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  SkewImplementation Home Away → SkewImplementation Away Home
reverseSkew I .going = coming I
reverseSkew I .coming = going I

-- By default the abstract computation is Home and the concrete
-- computation is Away. We leave with a realization witness r and
-- return with an observation witness o. Use reverseSkew to start
-- from the concrete side.
open SkewImplementation public renaming (going to realize; coming to observe)

-- A realization r and an observation o each name two states.
-- R.concreteState r is where concrete work starts, O.concreteState o
-- where we read the result. Orient both spans alike to name their legs.
private
  module DirectionalCrossing {ℓ} {A C : Computation {ℓ}} (J : Implementation A C) where
    open Category (View.W J) public
    open DirectionalView J public

module DirectionalSkewView {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  R O : Computation {ℓ}
  R = SkewView.Going I
  O = SkewView.Coming I
  module R = DirectionalCrossing (realize I)
  module O = DirectionalCrossing (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → SkewImplementation A C
  aligned I .going = I
  aligned I .coming = converseSpan I

  realizeAligned : (I : Implementation A C) → realize (aligned I) ≡ I
  realizeAligned I = refl
