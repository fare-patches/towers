{-
  Two workers independently compress two blocks of data. The upper
  layer records only the first block as finished, the lower only the
  second. Neither can reach the other's state without undoing work.
  Yet each can finish the remaining block and reach the same state.

  A state of the composite bridge records both accounts a and x,
  a common future z and the work each still has to do to reach it.
  As the layers run, z can advance too. Each layer must account for
  the same work whether it catches up before or after the advance.

  To resume execution, we need to get from the state a supplied by
  the upper layer to a state x accepted by the lower one. To observe,
  we need to get from x to a. Each advance must fit its own budget.
  A common future alone guarantees neither direction.

  For a run from realization to observation, the upper layer must
  account for the initial advance, the work reported by the lower
  layer and the final advance, in that order.
-}
module Towers.Skew.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Cospan
open import Towers.Implementation
open import Towers.Test using (Test; anyTransition)
open import Towers.Skew.Base using (SkewImplementation; realization; observation)

module Stack {ℓ} {A M C : Computation {ℓ}}
             (U : SkewImplementation A M) (L : SkewImplementation M C)
             (toObservation toRealization : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    open CospanMaps M using (companion; conjoint)

  open SkewImplementation
  stack : SkewImplementation A C

  -- The middle states are related by a cospan a → z ← x. For
  -- independent tasks, pair the advances componentwise, even when
  -- different layers are ahead on different tasks. See Cicala2019.
  stack .history = composeViaCospan U.history L.history

  -- In both directions the machine identifies the lower point first.
  -- Resume from the upper point and advance to the lower one.
  stack .Point realization =
    Σ[ s ∈ L.Point realization ] Σ[ r ∈ U.Point realization ]
    Σ[ d ∈ M [ U.concreteState (U.atPoint realization r) ,
                L.abstractState (L.atPoint realization s) ] ] toRealization d
  -- Observe from the lower point and advance to the upper one.
  stack .Point observation =
    Σ[ v ∈ L.Point observation ] Σ[ o ∈ U.Point observation ]
    Σ[ u ∈ M [ L.abstractState (L.atPoint observation v) ,
                U.concreteState (U.atPoint observation o) ] ] toObservation u
  -- At realization x is already at the common future, so the right
  -- leg is the identity. At observation a is there, so the left leg
  -- is the identity. See Niefield2012 for companion and conjoint.
  stack .atPoint realization (s , r , d , _) =
    ((U.atPoint realization r , L.atPoint realization s) , _) , companion d .snd
  stack .atPoint observation (v , o , u , _) =
    ((U.atPoint observation o , L.atPoint observation v) , _) , conjoint u .snd

-- Allow any middle transition when no slack policy is specified.
composeSkew : ∀ {ℓ} {A M C : Computation {ℓ}} →
  SkewImplementation A M → SkewImplementation M C → SkewImplementation A C
composeSkew {M = M} U L = Stack.stack U L (anyTransition M) (anyTransition M)
