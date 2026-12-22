-- Select the entry and exit points of a history. Runs between
-- selected entries can still pass through any unmarked entries.
module Towers.Skew.Crossings where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Instances.Induced
open import Cubical.Categories.Functor.Base using (_∘F_)
open import Cubical.Categories.Span.Base using (span; converseSpan)
open import Towers.Implementation
open import Towers.Skew.Base public
open import Cubical.Categories.Category using (Category)

module Marked {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I public

  module At (k : Kind) where
    open Induced B (atPoint k) public renaming (induced to points; include to includePoint)

    crossing : Implementation A C
    crossing = span points (abstractLeg ∘F includePoint) (concreteLeg ∘F includePoint)

  realize = At.crossing realization
  observe = converseSpan (At.crossing observation)

open Marked public using (realize; observe)
open SkewImplementation using (history; Point; atPoint)

-- View both sets of points in the same abstract-to-concrete direction.
module DirectionalSkewView {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private module H = Marked I
  R = H.At.points realization
  O = H.At.points observation
  module R where
    open Category R public
    open Implementation (H.At.crossing realization) public
  module O where
    open Category O public
    open Implementation (H.At.crossing observation) public

-- For an aligned layer, take the original span as the whole history.
-- Each witness can serve either purpose, so even a mixed transition
-- is precisely an original witness transition, with both projections.
aligned : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → SkewImplementation A C
aligned I .history = I
aligned I .Point _ = Implementation.B.ob I
aligned I .atPoint _ x = x

-- Exchange the computations and the purposes of their safe points.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} → SkewImplementation A C → SkewImplementation C A
reverseSkew I .history = converseSpan (history I)
reverseSkew I .Point realization = Point I observation
reverseSkew I .Point observation = Point I realization
reverseSkew I .atPoint realization = atPoint I observation
reverseSkew I .atPoint observation = atPoint I realization
