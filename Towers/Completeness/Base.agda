{-
  Completeness lifts a requested abstract transition from a specified
  representative. Each layer chooses its own tests for simplicity.
-}
module Towers.Completeness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  Completeness : Test A → Test C → Type ℓ
  Completeness isSimpleA isSimpleC = (x : O.ob) {z : Category.ob A}
    (h : A [ Φ ⟅ x ⟆ , z ]) → isSimpleA h →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] isSimpleC (effect g) ×
      (Σ[ p ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ Φ ⟅ x ⟆ , p i ])
        (Functor.F-hom Φ g) h)

  CompletenessForAllTransitions : Type ℓ
  CompletenessForAllTransitions =
    Completeness (λ _ → Unit* {ℓ}) (λ _ → Unit* {ℓ})

module _ {ℓ} {M : System {ℓ}} where
  -- MU and ML are the simplicity tests on M chosen by U and L.
  MiddleCompatible : Test M → Test M → Type ℓ
  MiddleCompatible isSimpleMU isSimpleML =
    ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u
