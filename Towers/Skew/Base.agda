{-
  A debugger can stop the machine where it knows how to read the
  source variables. To resume after an edit, it may need a different
  point where it knows how to put those variables back in registers.

  Think of W as one log of possible runs. Each entry pairs a source
  state with a machine state. Mark the entries we can read (O) and
  those we can resume from (R). An entry can have both marks or neither.
  A run from R to O records what the machine did and what that meant
  for the source program. We need no entry for every instruction.

  SkewImplementation takes this history and the two families of marks.
  It derives both crossings and both mixed correspondences below.
  For related work see ../../README.md#the-four-kinds-of-transition.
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

  -- Two ways to resume can name the same entry but carry different
  -- evidence, such as two proofs that the slack fits the budget.
  -- UniqueEndpoints requires names of the same kind over one concrete
  -- state to agree. Here we keep every transition between the entries.
  -- Write I for the whole skew implementation. Its witness category W
  -- is its waist, the common apex of A ← W → C and O → W ← R.
  -- Both includePoint functors keep the runs of W unchanged, so the
  -- same projections φ and j explain runs between any two marks.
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
