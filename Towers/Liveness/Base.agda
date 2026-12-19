{-
  Positions are indexed by cumulative effects. A witness may distinguish
  repeated visits. Strong liveness observes progress at a supplied
  position. Liveness allows an observation to lag behind that position.
-}
module Towers.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Liveness.Staggered

module _ {ℓ} where
  module _ (C : System {ℓ}) (x : Category.ob C) where
    -- Membership may record which occurrence of an effect was reached.
    Effects : Type (ℓ-suc ℓ)
    Effects = ∀ {y} → C [ x , y ] → Type ℓ

    Productive : Test C → Effects → Type ℓ
    Productive S T = ∀ {y} (f : C [ x , y ]) → T f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ] S g × T (f ⋆⟨ C ⟩ g)

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    Hit : Test A → (x : O.ob) → Effects C (concrete x) → Type ℓ
    Hit P x T =
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        T (effect f) × P (Functor.F-hom φ {x} {y} f)

    StrongLiveness : Test A → Test C → Type (ℓ-suc ℓ)
    StrongLiveness P S = (x : O.ob) (T : Effects C (concrete x)) →
      T (Category.id C) → Productive C _ S T → Hit P x T

  -- Include the lag both at the start and at the hit.
  Liveness : {A C : System {ℓ}} → Implementation A C →
    Test A → Test C → Type (ℓ-suc ℓ)
  Liveness {C = C} I = StrongLiveness (staggered I (idImpl C))

  -- Prepending the initial lag preserves a progress or length test.
  StableUnderPrepending : (C : System {ℓ}) → Test C → Type ℓ
  StableUnderPrepending C Q = ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
    Q f → Q (d ⋆⟨ C ⟩ f)
