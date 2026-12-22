{-
  Adjacent layers may have no safe point in common. To observe
  a machine state at source level, we may have to advance the
  bytecode computation from a point the machine can report to
  one the source debugger can read. We call this transition slack.

  Resuming may require more slack to reach a point the machine
  can realize. Both transitions go forward, so the two crossings
  need not undo each other.

  A crossing pair consists of two independent spans,
  each with its own apex, one for observation, the other for realization,
  each with its own witnesses and transition categories, that need not match.
  Neither direction has to be total.
  This suffices for constructions that inspect one crossing at a
  time, such as testing slack. To stitch alternating transitions use
  SkewImplementation in Towers.Skew.Base. Its history also determines
  which abstract transitions account for concrete execution.

  The simple special case of an aligned implementation
  uses the same relation in both directions.
-}
module Towers.Skew.Pair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

-- A departure and a return are independent choices. A machine can
-- resume from one bytecode safe point and report another.
record CrossingPair {ℓ} (Home Away : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    going : Journey Home Away
    coming : Journey Away Home

open CrossingPair

module SkewView {ℓ} {Home Away : Computation {ℓ}} (I : CrossingPair Home Away) =
  Crossings (going I) (coming I)

-- Exchange the crossings. Time still goes forward on both sides.
reverseSkew : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  CrossingPair Home Away → CrossingPair Away Home
reverseSkew I .going = coming I
reverseSkew I .coming = going I

-- By default the abstract computation is Home and the concrete
-- computation is Away. We leave with a realization witness r and
-- return with an observation witness o. Use reverseSkew to start
-- from the concrete side.
open CrossingPair public renaming (going to realize; coming to observe)

-- A realization r and an observation o each name two states.
-- R.concreteState r is where concrete work starts, O.concreteState o
-- where we read the result. Orient both spans alike to name their legs.
private
  module DirectionalCrossing {ℓ} {A C : Computation {ℓ}} (J : Implementation A C) where
    open Category (Implementation.B J) public
    open Implementation J public

module DirectionalSkewView {ℓ} {A C : Computation {ℓ}} (I : CrossingPair A C) where
  R O : Computation {ℓ}
  R = SkewView.Going I
  O = SkewView.Coming I
  module R = DirectionalCrossing (realize I)
  module O = DirectionalCrossing (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → CrossingPair A C
  aligned I .going = I
  aligned I .coming = converseSpan I

  realizeAligned : (I : Implementation A C) → realize (aligned I) ≡ I
  realizeAligned I = refl

-- Independent spans need a rule relating the transitions on either side.
-- A shared bridge already supplies one by projecting its transitions.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : CrossingPair Home Away) where
  open SkewView I

  -- We left by x and return by y. What counts as evidence that h
  -- at home accounts for f away? Both crossings fix states on both
  -- sides, even when those states alone would not identify x or y.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (x : Going.ob) (y : Coming.ob) →
    Home [ Going.homeState x , Coming.homeState y ] →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ

  -- Fix both crossings. Bring home a transition h and the evidence
  -- required by rel that h accounts for the transition f away.
  -- Saving the whole answer records how we accounted for f as well as h.
  Answer : TransitionCorrespondence → (x : Going.ob) (y : Coming.ob) →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ
  Answer rel x y f = Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ]
    rel x y h f

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open Journey I
  -- With one shared span, a transition g between witnesses tells us
  -- both what happened away and what to bring home.
  alignedCorrespondence : TransitionCorrespondence (aligned I)
  alignedCorrespondence x y h f = Σ[ g ∈ B [ x , y ] ]
    (awayTransition g ≡ f) × (homeTransition g ≡ h)
