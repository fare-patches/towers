{-
  A debugger can stop the machine where it knows how to read the
  source variables. To resume after an edit, it may need a different
  point where it knows how to put those variables back in registers.

  Think of B as one log of possible runs. Each entry pairs a source
  state with a machine state. Mark the entries we can read (O) and
  those we can resume from (R). An entry can have both marks or neither.
  A run from R to O records what the machine did and what that meant
  for the source program. We need no entry for every instruction.

  The bridge B of implementation I is the common apex of the span
  A ← B → C and the cospan O → B ← R.
  Skew.Crossings restricts the history to the marked endpoints.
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
    -- Two ways to resume may name the same entry but carry different
    -- evidence, for example that the slack fits a particular budget.
    Point : Kind → Type ℓ
    atPoint : (k : Kind) → Point k → B.ob

-- Only the designated endpoints change. In either direction we use
-- the transitions of the same bridge, including any unmarked states
-- through which the trip passes.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  module Observe = Return.Between history (atPoint realization) (atPoint observation)
  module Realize = Return.Between (converseSpan history) (atPoint observation) (atPoint realization)

  Observability = Observe.Returnability
  Realizability = Realize.Returnability
