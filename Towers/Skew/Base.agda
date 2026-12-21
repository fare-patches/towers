{-
  Keep observations and realizations in one computation of witnesses.
  Every transition records what happened on both sides. We can now
  stitch transitions even when the intermediate safe point is of the
  other kind. Both accounts of the work survive the stitch.

  Observe a counter, increment it in the abstract computation, realize
  the result, then let the concrete computation increment it again and
  observe. The two increments belong to a single change of observation.
  Stitching a longer history in pieces gives the same witness however
  we group the pieces. We only compose transitions we already have.

  An aligned layer uses the same points for both purposes. In general
  we select two families of points in a span. Restricting to each
  family gives the two original kinds of transition. Keeping both
  endpoints free gives the mixed transitions as well.

  Given the history span A ← W → C, supply only the two families of
  safe points and their maps into W. For either kind of endpoint we
  read the transitions directly from W. No comparison proofs are needed.

  Tag each selected point by its kind, even if one witness serves
  both purposes. For sets of points, each pair of kinds gives a span
  of sets of points with transitions as apex. This is the two-object
  case of Niefield2010. Compare Benabou2000 §7 for distributors.
  See ../../README.md#the-four-kinds-of-transition and ../../towers.bib.

  This packages the two pairings of ElKaoutit2008 (1.1) as composition
  in one category, with both projections functorial. See Lack2014.
  The pairings act between the witness categories. No quotient of
  crossings or choice of interpretation is needed.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (Span; converseSpan)
open import Towers.Implementation
import Towers.Skew.Pair as Pair
import Towers.Trips as Trips

data Kind : Type where
  realization observation : Kind

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    history : Implementation A C
  open DirectionalView history public
  field
    Point : Kind → Type ℓ
    atPoint : (k : Kind) → Point k → W.ob

  -- Different names for a point are harmless. We retain every
  -- transition between the selected points, including its evidence.
  module At (k : Kind) where
    open Category
    open Functor
    open Span
    points : Computation {ℓ}
    points .ob = Point k
    points .Hom[_,_] x y = W [ atPoint k x , atPoint k y ]
    points .id = W.id
    points ._⋆_ = W._⋆_
    points .⋆IdL = W.⋆IdL
    points .⋆IdR = W.⋆IdR
    points .⋆Assoc = W.⋆Assoc
    points .isSetHom = W.isSetHom

    includePoint : Functor points W
    includePoint .F-ob = atPoint k
    includePoint .F-hom f = f
    includePoint .F-id = refl
    includePoint .F-seq _ _ = refl

    crossing : Implementation A C
    crossing .apex = points
    crossing .left = abstractLeg ∘F includePoint
    crossing .right = concreteLeg ∘F includePoint

  crossings : Pair.CrossingPair A C
  crossings .Pair.realize = At.crossing realization
  crossings .Pair.observe = converseSpan (At.crossing observation)

  going = Pair.realize crossings
  coming = Pair.observe crossings

  -- A concrete excursion starts at a realization and ends at an
  -- observation. Keep the history arrow as evidence. Saving just h
  -- can lose the way the concrete work was grouped into abstract steps.
  correspondence : Trips.Along.TransitionCorrespondence going coming
  correspondence r o h f =
    Σ[ t ∈ W [ atPoint realization r , atPoint observation o ] ]
      (concreteTransition t ≡ f) × (abstractTransition t ≡ h)

  -- In the other direction a chosen history arrow accounts for an
  -- abstract run between an observation and a realization. It can
  -- join two concrete excursions when their witness endpoints match.
  -- Composition in W does not promise that such a bridge exists.
  reverseCorrespondence : Trips.Along.TransitionCorrespondence coming going
  reverseCorrespondence o r f h =
    Σ[ t ∈ W [ atPoint observation o , atPoint realization r ] ]
      (abstractTransition t ≡ h) × (concreteTransition t ≡ f)

open SkewImplementation public using (crossings; correspondence; reverseCorrespondence)
open SkewImplementation public renaming (going to realize; coming to observe)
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
aligned I .Point _ = View.W.ob I
aligned I .atPoint _ x = x

-- Exchange the computations and the purposes of their safe points.
-- This transports coherence. Interpretability has its own direction.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} → SkewImplementation A C → SkewImplementation C A
reverseSkew I .history = converseSpan (history I)
reverseSkew I .Point realization = Point I observation
reverseSkew I .Point observation = Point I realization
reverseSkew I .atPoint realization = atPoint I observation
reverseSkew I .atPoint observation = atPoint I realization
