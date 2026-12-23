{-
  A JourneyPair gives us a journey out and a journey back. Each has
  its own bridge. If each journey works on its own, can we account
  for the whole trip?

  In Counterexamples.Fixtures.TwoFlags, the machine has one state.
  We can start it with both flags set, but reading it back reports
  both flags clear. Since the flags can only be set, even doing
  nothing on the machine leaves us with no explanation for the trip.

  For a skew implementation, Skew.Base derives both journeys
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
open import Cubical.Categories.Span.Comma using (restrictedCommaCompose)
open import Cubical.Foundations.Equiv using (_≃_; equivFun)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Towers.Crossability using (Departures)
open import Towers.Appendix.Totality using (TotalCrossability)

-- The first journey may leave us short of the point where the
-- second can start. Keep the middle transition as slack. Only
-- middle states supplied by the first journey need a way out.
-- Travel in either direction, taking U first and L second.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Journey A M) (L : Journey M C) where
  private module First = Journey U

  -- A departure through both layers records exactly the two
  -- departures in sequence, including the evidence for each test.
  departuresComposeEquiv : (first : Test A) (middle : Test M) (a : Category.ob A) →
    (Σ[ u ∈ Departures U first a ] Departures L middle (First.awayState (u .fst))) ≃
    Departures (restrictedCommaCompose U L middle) first a
  departuresComposeEquiv first middle a = isoToEquiv (iso
    (λ { ((x , f , sf) , y , d , sd) → (((x , y) , d) , sd) , f , sf })
    (λ { ((((x , y) , d) , sd) , f , sf) → (x , f , sf) , y , d , sd })
    (λ _ → refl) (λ _ → refl))

  totalCrossabilityCompose : {first : Test A} {middle : Test M} →
    TotalCrossability U first →
    (∀ x → Departures L middle (First.awayState x)) →
    TotalCrossability (restrictedCommaCompose U L middle) first
  totalCrossabilityCompose {first} {middle} start finish a =
    equivFun (departuresComposeEquiv first middle a) (start a , finish (start a .fst))

-- For independent journeys, compose the two directions separately.
-- Skew.Composition builds both directions from a single bridge.
module BudgetedPair {ℓ} {A M C : Computation {ℓ}}
                (U : JourneyPair A M) (L : JourneyPair M C)
                (observationSlack realizationSlack : Test M) where
  composite : JourneyPair A C
  composite .going = restrictedCommaCompose (going U) (going L) realizationSlack
  composite .coming = restrictedCommaCompose (coming L) (coming U) observationSlack

-- Only clients of independent journeys need this view of a skew implementation.
import Towers.Skew.Base as K

module FromBridge {ℓ} {A C : Computation {ℓ}} (I : K.SkewImplementation A C) where
  open K.SkewImplementation I using (bridgeSpan; realizeAt; observeAt)
  crossings : JourneyPair A C
  crossings .realize = K.realize I
  crossings .observe = K.observe I

  correspondence : TransitionCorrespondence crossings
  correspondence r o = alignedCorrespondence bridgeSpan
    (realizeAt r) (observeAt o)

  reverseCorrespondence : TransitionCorrespondence (reverseSkew crossings)
  reverseCorrespondence o r = alignedCorrespondence (converseSpan bridgeSpan)
    (observeAt o) (realizeAt r)
