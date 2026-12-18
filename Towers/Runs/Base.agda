{-
  A productive tree describes the prefixes of a run. Ordinary liveness
  allows a cut inside a step. Strong liveness requires a hit at one of
  the chosen positions.
-}
module Towers.Runs.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} where

  -- A productive tree of cumulative transitions. Membership may carry a
  -- position in a particular infinite run, even if a transition repeats.
  module Tree (C : System {ℓ}) (x : Category.ob C) where
    Nodes = ∀ {y} → C [ x , y ] → Type ℓ
    Productive : Test C → Nodes → Type ℓ
    Productive S T = ∀ {y} (f : C [ x , y ]) → T f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ] S g × T (f ⋆⟨ C ⟩ g)
    PrefixClosed : Nodes → Type ℓ
    PrefixClosed T = ∀ {y z} (f : C [ x , y ]) (g : C [ y , z ]) →
      T (f ⋆⟨ C ⟩ g) → T f

  module Runs {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    Hit : Test A → (x : O.ob) → Tree.Nodes C (concrete x) → Type ℓ
    Hit P x T =
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        T (effect f) × P (Functor.F-hom Φ {x} {y} f)

    Liveness : Test A → Test C → Type (ℓ-suc ℓ)
    Liveness P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T →
        Tree.PrefixClosed C _ T → Hit P x T

    StrongLiveness : Test A → Test C → Type (ℓ-suc ℓ)
    StrongLiveness P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T → Hit P x T
