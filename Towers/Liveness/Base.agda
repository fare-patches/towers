{-
  An acceptable future is a family indexed by cumulative effects.
  Witnesses can distinguish repeated occurrences of the same effect.
  Strong liveness requires the observed concrete effect itself to be
  acceptable. Ordinary liveness allows an initial lag and a residual.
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
    AcceptableFuture : Type (ℓ-suc ℓ)
    AcceptableFuture = ∀ {y} → C [ x , y ] → Type ℓ

    Productive : Test C → AcceptableFuture → Type ℓ
    Productive progress acceptableFuture =
      ∀ {y} (f : C [ x , y ]) → acceptableFuture f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        progress g × acceptableFuture (f ⋆⟨ C ⟩ g)

  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    Hit : Test A → (x : O.ob) → AcceptableFuture C (concrete x) → Type ℓ
    Hit progress x acceptableFuture =
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        acceptableFuture (effect f) × progress (Functor.F-hom φ {x} {y} f)

    StrongLiveness : Test A → Test C → Type (ℓ-suc ℓ)
    StrongLiveness abstractProgress concreteProgress =
      (x : O.ob) (acceptableFuture : AcceptableFuture C (concrete x)) →
      acceptableFuture (Category.id C) →
      Productive C _ concreteProgress acceptableFuture →
      Hit abstractProgress x acceptableFuture

  -- Include the lag both at the start and at the hit.
  Liveness : {A C : System {ℓ}} → Implementation A C →
    Test A → Test C → Type (ℓ-suc ℓ)
  Liveness {C = C} I = StrongLiveness (staggered I (idImpl C))

  -- Prepending the initial lag preserves a progress or length test.
  StableUnderPrepending : (C : System {ℓ}) → Test C → Type ℓ
  StableUnderPrepending C Q = ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
    Q f → Q (d ⋆⟨ C ⟩ f)
