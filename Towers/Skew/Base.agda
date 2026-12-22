{-
  A debugger can stop the machine where it knows how to read the
  source variables. To resume after an edit, it may need a different
  point where it knows how to put those variables back in registers.

  Each state of the bridge B pairs a source state with a machine state.
  An observation point (O) tells us where we can read the machine.
  A realization point (R) tells us where we can resume execution.
  The same bridge state can serve both purposes, either one, or neither.

  A transition in B from a realization point to an observation point
  records what the machine did and what that meant for the source program.

  The bridge B of implementation I is the common apex of the span
  A ← B → C and the cospan O → B ← R.
  Skew.Crossings derives O and R from B and the two maps into it.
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
    history : Implementation A C
  open Implementation history public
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
  module Observe = Return.Between history (atPoint realization) (atPoint observation)
  module Realize = Return.Between (converseSpan history) (atPoint observation) (atPoint realization)

  Observability = Observe.Returnability
  Realizability = Realize.Returnability
