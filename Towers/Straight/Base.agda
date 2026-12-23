{-
  A straight implementation offers a synchronous interface
  between the abstract and concrete computations.
  Every bridge state is a safe point at which we can observe
  and resume without advancing either computation.

  When composing two straight implementations, the two layers
  must agree on the state of the intermediate computation at
  each composite safe point, and on everything the intermediate
  computation distinguishes about transitions between such points.
-}
module Towers.Straight.Base where

open import Cubical.Foundations.Prelude
import Cubical.Categories.Span.Base as S
open import Towers.Bridge public

module _ {ℓ} where
  -- Use the whole bridge for both directions of crossing.
  StraightImplementation : Computation {ℓ} → Computation {ℓ} → Type (ℓ-suc ℓ)
  StraightImplementation = Bridge

  module StraightImplementation {A C : Computation {ℓ}} (I : StraightImplementation A C) =
    Bridge I

  private variable
    A M C : Computation {ℓ}

  -- A computation implements itself by pairing each state and transition
  -- with itself. Both legs are identity functors.
  idImpl : (A : Computation {ℓ}) → StraightImplementation A A
  idImpl = S.idSpan

  -- Stack U : A ← B → M above L : M ← D → C. A state of the
  -- composite pairs a state of B with a state of D that names the
  -- same M-state. A transition pairs two runs that agree on the
  -- entire M-transition, including its effects. This is the pullback
  -- of the two middle legs. Towers.Straight.Composition explains the
  -- resulting constraints. Towers.Skew.Composition shows how to
  -- relax them.
  _I⋆_ : StraightImplementation A M → StraightImplementation M C →
         StraightImplementation A C
  _I⋆_ = S.composeSpan
