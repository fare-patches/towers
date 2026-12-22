-- Select the entry and exit points of a history. Runs between
-- selected entries can still pass through any unmarked entries.
module Towers.Skew.Crossings where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Instances.Induced
open import Cubical.Categories.Functor.Base using (_∘F_)
open import Cubical.Categories.Span.Base using (span; converseSpan)
open import Towers.Implementation
open import Towers.Skew.Base public
import Towers.Skew.Pair as Pair
import Towers.Trips as Trips

module Marked {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I public

  module At (k : Kind) where
    open Induced B (atPoint k) public renaming (induced to points; include to includePoint)

    crossing : Implementation A C
    crossing = span points (abstractLeg ∘F includePoint) (concreteLeg ∘F includePoint)

  crossings : Pair.CrossingPair A C
  crossings .Pair.realize = At.crossing realization
  crossings .Pair.observe = converseSpan (At.crossing observation)

  going = Pair.realize crossings
  coming = Pair.observe crossings

  -- Marking changes only the endpoints. In either direction keep
  -- the same witness transition and both projections as in Trips.
  correspondence : Trips.Along.TransitionCorrespondence going coming
  correspondence r o = Trips.alignedCorrespondence history
    (atPoint realization r) (atPoint observation o)

  reverseCorrespondence : Trips.Along.TransitionCorrespondence coming going
  reverseCorrespondence o r = Trips.alignedCorrespondence (converseSpan history)
    (atPoint observation o) (atPoint realization r)

open Marked public using (crossings; correspondence; reverseCorrespondence)
open Marked public renaming (going to realize; coming to observe)
  using ()
open SkewImplementation using (history; Point; atPoint)

module SkewView {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) =
  Pair.SkewView (crossings I)

module DirectionalSkewView {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) =
  Pair.DirectionalSkewView (crossings I)

-- For an aligned layer, take the original span as the whole history.
-- Each witness can serve either purpose, so even a mixed transition
-- is precisely an original witness transition, with both projections.
aligned : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → SkewImplementation A C
aligned I .history = I
aligned I .Point _ = Implementation.B.ob I
aligned I .atPoint _ x = x

-- Exchange the computations and the purposes of their safe points.
-- This transports coherence. Interpretability has its own direction.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} → SkewImplementation A C → SkewImplementation C A
reverseSkew I .history = converseSpan (history I)
reverseSkew I .Point realization = Point I observation
reverseSkew I .Point observation = Point I realization
reverseSkew I .atPoint realization = atPoint I observation
reverseSkew I .atPoint observation = atPoint I realization
