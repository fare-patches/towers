{-
  In an implementation achieved by composing multiple layers,
  especially written by different teams, we cannot expect
  the existence of through-observable states that map from
  the lowest to the highest computations. Instead, when trying to
  observe the lower computation or realize an upper computation,
  there may each time be a lag—and always forward, because
  in general you cannot undo transitions, only move forward.
  Thus observing may go forward a bit, and so may realizing,
  and in general the two will not quite be inverses.

  A skew implementation therefore has two independent spans,
  each with its own apex, one for observation, the other for realization,
  each with its own witnesses and transition categories, that need not match.
  Neither direction has to be total.
  For both observation and realization, soundness is the lower leg of the span
  (left for observe, right for realize) being a full embedding.
  Compatibility between the two spans is expressed by separate properties.

  The simple special case of an aligned implementation
  uses the same relation in both directions.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    realize : Implementation A C
    observe : Implementation C A

open SkewImplementation

-- In the ordinary orientation A ← X → C, each witness in X relates
-- two states. Each transition in X relates two transitions. Project
-- either one to A with φ or to C with j.
module WitnessView {ℓ} {A C : Computation {ℓ}} (J : Implementation A C) where
  open Category (View.O J) public
  open View J public using (φ; j)
    renaming (concrete to concreteState; effect to concreteTransition)

  abstractState : ob → Category.ob A
  abstractState = Functor.F-ob φ

  abstractTransition : ∀ {x y} → View.O J [ x , y ] →
    A [ abstractState x , abstractState y ]
  abstractTransition = Functor.F-hom φ

-- We store each span in the direction we use it. To name its legs
-- as in an ordinary implementation, put A on the left in both views.
-- Taking the converse exchanges the legs and leaves the transitions
-- alone. Thus j is always the leg that soundness requires to be a
-- full embedding, even when we use it backwards to observe C.
module SkewView {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  O : Computation {ℓ}
  O = View.O (observe I)
  R : Computation {ℓ}
  R = View.O (realize I)

  module O = WitnessView (converseSpan (observe I))
  module R = WitnessView (realize I)

-- An aligned implementation shares the same span in both directions.
module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → SkewImplementation A C
  aligned I .realize = I
  aligned I .observe = converseSpan I

  realizeAligned : (I : Implementation A C) → realize (aligned I) ≡ I
  realizeAligned I = refl

-- Exchange the roles of the computations and their spans.
-- Transitions within each computation still go forward.
-- Soundness is a separate question. After reversal the other leg
-- of each span would have to be a full embedding.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} →
  SkewImplementation A C → SkewImplementation C A
reverseSkew I .realize = observe I
reverseSkew I .observe = realize I
