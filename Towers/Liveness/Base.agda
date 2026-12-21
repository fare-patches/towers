{-
  An acceptable future is a family indexed by composite transitions.
  Witnesses can distinguish repeated occurrences of the same composite transition.
  Strong liveness requires the observed concrete transition itself to be
  acceptable. Ordinary liveness allows initial slack and a residual.
-}
module Towers.Liveness.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)
open import Towers.Comma

open Progress using (isProgress)

module _ {ℓ} where
  module _ (C : Computation {ℓ}) (x : Category.ob C) where
    -- Membership may record which occurrence of a transition was reached.
    AcceptableFuture : Type (ℓ-suc ℓ)
    AcceptableFuture = ∀ {y} → C [ x , y ] → Type ℓ

    -- Every acceptable transition has a progressing extension that remains
    -- acceptable. A rooted family also accepts the identity.
    Productive : Progress C ℓ → AcceptableFuture → Type ℓ
    Productive progress acceptableFuture =
      ∀ {y} (f : C [ x , y ]) → acceptableFuture f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        isProgress progress g × acceptableFuture (f ⋆⟨ C ⟩ g)

  module _ {A C : Computation {ℓ}} (I : Implementation A C) where
    open DirectionalView I
    Hit : Progress A ℓ → (x : W.ob) → AcceptableFuture C (concreteState x) → Type ℓ
    Hit progress x acceptableFuture =
      Σ[ y ∈ W.ob ] Σ[ f ∈ W.Hom[ x , y ] ]
        acceptableFuture (concreteTransition f) ×
        isProgress progress (abstractTransition {x} {y} f)

    StrongLiveness : Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
    StrongLiveness abstractProgress concreteProgress =
      (x : W.ob) (acceptableFuture : AcceptableFuture C (concreteState x)) →
      acceptableFuture (Category.id C) →
      Productive C _ concreteProgress acceptableFuture →
      Hit abstractProgress x acceptableFuture

  -- The initial slack goes from the last observation to the current
  -- state. This slack followed by some acceptable transition must factor into
  -- an observation of abstract progress followed by new slack.
  Liveness : {A C : Computation {ℓ}} → Implementation A C →
    Progress A ℓ → Progress C ℓ → Type (ℓ-suc ℓ)
  Liveness {C = C} I = StrongLiveness (commaCompose I (idImpl C))
