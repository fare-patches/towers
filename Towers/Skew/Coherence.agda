{-
  This optional construction proves that histories stitch consistently.
  It can still admit spurious observable behavior (see Skew.Trips).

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

  This packages the two pairings of ElKaoutit2008 (1.1) as composition
  in one category, with both projections functorial. See Lack2014.
  The pairings act between the witness categories. No quotient of
  crossings or choice of interpretation is needed.
-}
module Towers.Skew.Coherence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (Span; converseSpan)
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Trips using (TransitionCorrespondence)

data Kind : Type where
  realization observation : Kind

record Coherent {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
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

  skew : SkewImplementation A C
  skew .realize = At.crossing realization
  skew .observe = converseSpan (At.crossing observation)

  -- Keep the actual mixed transition. Existence and agreement of
  -- answers for a given concrete transition belong to Interpretability.
  correspondence : TransitionCorrespondence skew
  correspondence r o h f =
    Σ[ t ∈ W [ atPoint realization r , atPoint observation o ] ]
      (concreteTransition t ≡ f) × (abstractTransition t ≡ h)

  reverseCorrespondence : TransitionCorrespondence (reverseSkew skew)
  reverseCorrespondence o r f h =
    Σ[ t ∈ W [ atPoint observation o , atPoint realization r ] ]
      (abstractTransition t ≡ h) × (concreteTransition t ≡ f)

open Coherent
fromAligned : ∀ {ℓ} {A C : Computation {ℓ}} → Implementation A C → Coherent A C
fromAligned I .history = I
fromAligned I .Point _ = View.W.ob I
fromAligned I .atPoint _ x = x

-- Exchange the computations and the purposes of their safe points.
-- This transports coherence. Interpretability has its own direction.
switch : ∀ {ℓ} {A C : Computation {ℓ}} → Coherent A C → Coherent C A
switch I .history = converseSpan (history I)
switch I .Point realization = Point I observation
switch I .Point observation = Point I realization
switch I .atPoint realization = atPoint I observation
switch I .atPoint observation = atPoint I realization
