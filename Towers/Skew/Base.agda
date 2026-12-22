{-
  An optimizing compiler may fuse the end of one source statement
  with the beginning of the next. We can still observe the state
  between them by doing some work in an interpreter. Resuming from
  that state may require returning to the machine at a different point.
  See Towers.Skew for an example.

  The span A ← B → C pairs abstract and concrete states and relates
  their transitions. In the same bridge B, we select where we can
  resume (R) and where we can observe (O). A bridge state can serve
  either purpose, both or neither.

  A transition in B from R to O records what the machine did and what
  that meant for the source program. One from O to R records how the
  machine carried out a source request. Skew.Crossings constructs
  the two point categories and their inclusions O → B ← R.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Towers.Implementation
open import Cubical.Categories.Span.Base using (converseSpan)
import Towers.Return as Return

data Kind : Type where
  realization observation : Kind

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    bridgeSpan : Implementation A C
  open Implementation bridgeSpan public
  field
    -- Two ways to resume may name the same bridge state but carry different
    -- evidence, for example that the slack fits a particular budget.
    Point : Kind → Type ℓ
    atPoint : (k : Kind) → Point k → B.ob

-- Observation takes us from R to O. Realization takes us from O to R.
-- In either direction the run may pass through states where we can
-- neither inspect the machine nor resume it.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  module Observe = Return.Between bridgeSpan (atPoint realization) (atPoint observation)
  module Realize = Return.Between (converseSpan bridgeSpan) (atPoint observation) (atPoint realization)

  Observability = Observe.Returnability
  Realizability = Realize.Returnability
