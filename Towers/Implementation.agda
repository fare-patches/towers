{-
  A system is a category of states and transitions. An implementation
  of A in C is a span A ← O → C. Each object of O relates a concrete
  state j(x) to an abstract state Φ(x). Each morphism of O relates a
  concrete effect to its abstract interpretation.

  To stack two implementations, match the upper concrete state with
  the lower abstract state by a path in the middle system. The path
  pullback also matches transitions, including their effects.

  Neither leg is constrained. Towers.Soundness states when j presents
  O as a full subcategory of C.
-}
module Towers.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S

private
  variable
    ℓ ℓ' : Level

-- Each property chooses its own tests on transitions.
TransitionTest : Category ℓ ℓ' → (p : Level) →
  Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc p))
TransitionTest C p = ∀ {x y} → C [ x , y ] → Type p

Test : Category ℓ ℓ → Type (ℓ-suc ℓ)
Test {ℓ} C = TransitionTest C ℓ

module _ {ℓ} where
 System : Type (ℓ-suc ℓ)
 System = Category ℓ ℓ

 Implementation : System → System → Type (ℓ-suc ℓ)
 Implementation A C = S.Span A C ℓ ℓ

 private variable
  A M C : System

 IdImpl : (A : System) → Implementation A A
 IdImpl = S.idSpan

 _I⋆_ : Implementation A M → Implementation M C → Implementation A C
 _I⋆_ = S.composeSpan

 module View {A C : System} (I : Implementation A C) where
  open S.Span I public renaming (apex to O; left to Φ; right to j)
  module O = Category O

  concrete : O.ob → Category.ob C
  concrete = Functor.F-ob j

  effect : ∀ {x y} → O [ x , y ] → C [ concrete x , concrete y ]
  effect = Functor.F-hom j

  -- A witness retains the apex object and its path to the given state.
  ObservationWitness : Category.ob C → Type ℓ
  ObservationWitness = fiber concrete
