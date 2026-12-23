{-
  Even an identity layer can change what a composite implementation
  promises. Its interface may admit extra work, and we cannot in
  general discard that work while keeping both endpoints fixed.

  Take a flag that can be set but never cleared. Each identity layer
  can return immediately. Allow the intermediate transition to set the
  flag and a return may now have to report that change. If the only
  crossing point was the unset state, we may have lost it forever.

  This obstructs removal by a map of spans and can destroy full
  faithfulness of both concrete legs. See Experiments.SlackIdentity and
  Examples.SkewInterpretability for the ambiguity of the flag.
-}
module Towers.Examples.IdentityLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (false; true; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant using (Constant)
import Cubical.Categories.Span.Base as S
open import Cubical.Categories.Span.Map using (SpanMap)
open import Towers.Examples.Fixtures.Return using (Bottom; Label)
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Cubical.Categories.Span.Comma using (restrictedCommaCompose)
open import Towers.Experiments.Independent.BoundedSpotTrips
open import Towers.Experiments.Independent.Trips
open import Towers.Experiments.Independent.BoundedTrips
open import Towers.Experiments.SlackIdentity using (insertRight)

open SpanMap
open JourneyPair

module FlagLayer where
  any idle : Test Bottom
  any _ = Unit
  idle {x} {y} _ = x ≡ y

  flags = idImpl Bottom
  layer = aligned flags
  rel = alignedCorrespondence flags
  module B = BudgetedPair layer layer any any
  -- The two identity layers use the same relation in either direction.
  flagCorrespondence = compositeCorrespondence layer layer any any rel rel

  -- Start at abstract false and realize concrete true. The middle
  -- transition sets the flag before any further work is requested.
  changed : DirectionalSkewView.R.ob B.composite
  -- Let the intermediate advance set the flag between the layers.
  changed = (((false , true) , (λ ())) , tt)

open FlagLayer

-- Each layer alone meets the idle budget. The composite must allow
-- the flag change already present in the realization witness.
idleLayer : BoundedSpotTrip layer rel idle idle
-- Use the empty run at the current flag.
idleLayer = alignedBoundedSpotTrip flags idle idle refl refl

-- An idle abstract report would have to leave false unchanged.
-- The observation starts with a flag already set.
compositeCannotStayIdle : BoundedSpotTripAt B.composite flagCorrespondence idle idle changed → ⊥
-- After the advance, an idle return would have to clear the flag.
compositeCannotStayIdle ((((v , o) , u) , _) , d , _ , _ , p , _) =
  subst Label (sym p) (u (d tt))

open import Towers.Experiments.Independent.SlackImplementation using (withSlack; correspondenceWithSlack)

-- Adding an idle prefix cannot undo a change already recorded inside
-- the original composite.
private
  enriched = withSlack B.composite idle idle
  -- We can retain this mismatch even with an empty outside advance.
  stillChanged : SkewView.Going.ob enriched
  stillChanged = (((false , changed) , Category.id Bottom) , refl)

-- The abstract report must still include the original flag change.
slackCannotStayIdle : BoundedSpotTripAt enriched
  (correspondenceWithSlack B.composite idle idle flagCorrespondence)
  idle (noSlack Bottom) stillChanged → ⊥
-- Carry evidence of true through d, k and u. The idle report would
-- transport it back to false.
slackCannotStayIdle ((((_ , (((v , o) , u) , _)) , k) , _) , d , _ , _ , p , _) =
  subst Label (sym p) (u (k (d tt)))

-- Allow the incoming slack in the output budget and the same two
-- layers work for every realization witness.
private
  outer middle : TripBudget Bottom
  outer = budget idle any idle
  middle = budget any idle any

  innerTrip = boundedReturnabilityId Bottom any any tt
  outerTrip = boundedReturnabilityId Bottom idle idle refl

  -- Allow the intermediate flag to change on either return.
  both : BoundedTrips B.composite flagCorrespondence flagCorrespondence outer outer
  -- Compose each direction with the more permissive inner budget.
  both = boundedTripsCompose layer layer rel rel rel rel
    outer middle middle outer (λ _ _ _ _ → tt) (λ _ _ _ _ → tt)
    (innerTrip , outerTrip) (outerTrip , innerTrip)

-- The resulting immediate trips may account for a flag change.
bothReturnsAllowFlagChange :
  BoundedSpotTrips B.composite flagCorrespondence flagCorrespondence any idle any idle
-- Specialize both return guarantees to empty incoming runs.
bothReturnsAllowFlagChange =
  trips→spotTrips B.composite flagCorrespondence flagCorrespondence
  outer outer refl refl both

-- A right unit J would have to reproduce the identity span. In
-- particular, some witness would end at true. Its incoming slack can
-- always be replaced by a transition from false, keeping that target.
noRightUnit : (J : Bridge Bottom Bottom) →
  SpanMap flags (restrictedCommaCompose flags J any) →
  SpanMap (restrictedCommaCompose flags J any) flags → ⊥
-- Apply put at true. Change only the input to false. Mapping that
-- pair back with drop would identify false with true.
noRightUnit J put drop =
  let w = put .map ⟅ true ⟆
      y = w .fst .fst .snd
      -- Keep y and reach its intermediate state from false.
      z : Bridge.B.ob (restrictedCommaCompose flags J any)
      z = (((false , y) , (λ ())) , tt)
      e = (λ i → put .leg₂ (~ i) ⟅ true ⟆) ∙
          (λ i → drop .leg₂ (~ i) ⟅ z ⟆) ∙
          (λ i → drop .leg₁ i ⟅ z ⟆)
  in subst Label e tt

-- Specialize noRightUnit to the identity layer. Insertion is
-- available, so a map back would give the forbidden pair of maps.
noRemoval : SpanMap (restrictedCommaCompose flags flags any) flags → ⊥
-- Use insertRight for the map into the composite.
noRemoval = noRightUnit flags (insertRight flags any tt)

-- With just one represented intermediate state, even an unlimited output budget
-- cannot fix the problem. The intermediate slack leaves that point forever.
private
  -- Every abstract flag is represented by the clear intermediate flag.
  fixed : Bridge Bottom Bottom
  fixed = S.span Bottom (𝟙⟨ Bottom ⟩) (Constant Bottom Bottom false)

  module F = BudgetedPair (aligned fixed) layer any any

  -- The intermediate advance sets the flag beyond the upper image.
  escaped : DirectionalSkewView.R.ob F.composite
  escaped = (((false , true) , (λ ())) , tt)

-- Before stacking, we can return immediately.
fixedReturns : BoundedSpotTrip (aligned fixed) (alignedCorrespondence fixed) any any
-- Take the empty trip of the straight span.
fixedReturns = alignedBoundedSpotTrip fixed any any tt tt

-- After stacking, no choice of correspondence restores a return.
noReturnAfterEscape : (rel : TransitionCorrespondence F.composite) →
  BoundedSpotTripAt F.composite rel any any escaped → ⊥
-- Both the continuation d and the crossing u preserve a set bit.
-- Together they would have to clear it.
noReturnAfterEscape rel ((((v , o) , u) , _) , d , _) = u (d tt)
