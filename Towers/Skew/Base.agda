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
  Exact composition requires matching middle states, and thus in general
  yields too few combined observations and realizations—if any.
  Comma composition relaxes this requirement in Skew.Composition.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    realize : Implementation A C
    observe : Implementation C A

open SkewImplementation

-- An aligned implementation shares one apex in both directions.
module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → SkewImplementation A C
  aligned I .realize = I
  aligned I .observe = converseSpan I

  realizeAligned : (I : Implementation A C) → realize (aligned I) ≡ I
  realizeAligned I = refl

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Both directions require an exact match in the middle.
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U

-- Exchange the roles of the computations and their spans.
-- Transitions within each computation still run forward.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} →
  SkewImplementation A C → SkewImplementation C A
reverseSkew I .realize = observe I
reverseSkew I .observe = realize I
