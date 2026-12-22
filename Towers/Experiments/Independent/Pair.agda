{-
  A JourneyPair gives us a journey out and a journey back. Each has
  its own bridge. If each journey works on its own, can we account
  for the whole trip?

  In Counterexamples.Fixtures.TwoFlags, the machine has one state.
  We can start it with both flags set, but reading it back reports
  both flags clear. Since the flags can only be set, even doing
  nothing on the machine leaves us with no explanation for the trip.

  For a skew implementation, Skew.Crossings derives both journeys
  from a shared bridge. Its transitions supply the explanations.
-}
module Towers.Experiments.Independent.Pair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

record JourneyPair {ℓ} (Home Away : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  -- Reversing twice gives the original pair by definitional equality.
  eta-equality
  field
    going : Journey Home Away
    coming : Journey Away Home

open JourneyPair

-- Keep the original names Home and Away on the way back.
-- Exchange the legs of the return journey. Time still goes forward.
private
  module LegView {ℓ} {Home Away : Computation {ℓ}} (J : Journey Home Away) where
    open Journey J public
    open Journey.B J public

module SkewView {ℓ} {Home Away : Computation {ℓ}} (I : JourneyPair Home Away) where
  Going = Journey.B (going I)
  Coming = Journey.B (coming I)
  module Going = LegView (going I)
  module Coming = LegView (converseSpan (coming I))

-- Exchange the two journeys. Time still goes forward on both sides.
reverseSkew : ∀ {ℓ} {Home Away : Computation {ℓ}} →
  JourneyPair Home Away → JourneyPair Away Home
reverseSkew I .going = coming I
reverseSkew I .coming = going I

-- By default the abstract computation is Home and the concrete
-- computation is Away. We leave with a realization witness r and
-- return with an observation witness o. Use reverseSkew to start
-- from the concrete side.
open JourneyPair public renaming (going to realize; coming to observe)

-- A realization r and an observation o each name two states.
-- R.concreteState r is where concrete work starts, O.concreteState o
-- where we read the result. Orient both spans alike to name their legs.
private
  module DirectionalCrossing {ℓ} {A C : Computation {ℓ}} (J : Implementation A C) where
    open Category (Implementation.B J) public
    open Implementation J public

module DirectionalSkewView {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  R O : Computation {ℓ}
  R = SkewView.Going I
  O = SkewView.Coming I
  module R = DirectionalCrossing (realize I)
  module O = DirectionalCrossing (converseSpan (observe I))

module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → JourneyPair A C
  aligned I .going = I
  aligned I .coming = converseSpan I

-- Independent spans need a rule relating the transitions on either side.
-- A shared bridge already supplies one by projecting its transitions.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : JourneyPair Home Away) where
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

open import Towers.Test using (Test)
open import Towers.Comma using (restrictedCommaCompose)

-- For independent journeys, compose the two directions separately.
-- Skew.Composition builds both directions from a single bridge.
module BudgetedPair {ℓ} {A M C : Computation {ℓ}}
                (U : JourneyPair A M) (L : JourneyPair M C)
                (observationSlack realizationSlack : Test M) where
  composite : JourneyPair A C
  composite .going = restrictedCommaCompose (going U) (going L) realizationSlack
  composite .coming = restrictedCommaCompose (coming L) (coming U) observationSlack

-- Only clients of independent journeys need this view of a skew implementation.
import Towers.Skew.Crossings as K

module FromBridge {ℓ} {A C : Computation {ℓ}} (I : K.SkewImplementation A C) where
  open K.SkewImplementation I
  crossings : JourneyPair A C
  crossings .realize = K.realize I
  crossings .observe = K.observe I

  correspondence : TransitionCorrespondence crossings
  correspondence r o = alignedCorrespondence bridgeSpan
    (atPoint K.realization r) (atPoint K.observation o)

  reverseCorrespondence : TransitionCorrespondence (reverseSkew crossings)
  reverseCorrespondence o r = alignedCorrespondence (converseSpan bridgeSpan)
    (atPoint K.observation o) (atPoint K.realization r)
