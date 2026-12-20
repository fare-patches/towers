{-
  A computation is a category of states and transitions. An implementation
  of A in C is a span A ← O → C. Each object of O relates a concrete
  state j(x) to an abstract state φ(x). Each morphism of O relates a
  concrete effect to its abstract interpretation.

  To stack two implementations, match the upper concrete state with
  the lower abstract state by a path in the middle computation. The path
  pullback also matches transitions, including their effects.

  Neither leg is constrained. Towers.Soundness asks whether each concrete
  transition lifts uniquely once its two witnesses are fixed.
-}
module Towers.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S

module _ {ℓ} where
  -- Use one level so that stacking any two layers stays in Computation.
  Computation : Type (ℓ-suc ℓ)
  Computation = Category ℓ ℓ

  Implementation : Computation → Computation → Type (ℓ-suc ℓ)
  Implementation A C = S.Span A C ℓ ℓ

  private variable
    A M C : Computation

  idImpl : (A : Computation) → Implementation A A
  idImpl = S.idSpan

  _I⋆_ : Implementation A M → Implementation M C → Implementation A C
  _I⋆_ = S.composeSpan

  module View {A C : Computation} (I : Implementation A C) where
    open S.Span I public renaming (apex to O; left to φ; right to j)
    module O = Category O

    concrete : O.ob → Category.ob C
    concrete = Functor.F-ob j

    effect : ∀ {x y} → O [ x , y ] → C [ concrete x , concrete y ]
    effect = Functor.F-hom j

    -- A witness retains the apex object and its path to the given state.
    ObservationWitness : Category.ob C → Type ℓ
    ObservationWitness = fiber concrete
