{-
  Progress is a property of a system's transitions. A composite makes
  progress whenever either factor does. Dynamics relates the progress
  criteria of two systems connected by an implementation.
-}
module Towers.Progress.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

private variable
  ℓ ℓ' : Level

record Progress (A : Category ℓ ℓ') ℓa :
  Type (ℓ-max (ℓ-suc ℓa) (ℓ-max ℓ ℓ')) where
  no-eta-equality
  field
    isProgress : ∀ {a a'} → A [ a , a' ] → Type ℓa
    idIsNotProgress : ∀ {a} → isProgress (Category.id A {a}) → ⊥
    transˡ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress g → isProgress (f ⋆⟨ A ⟩ g)
    transʳ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
               → isProgress f → isProgress (f ⋆⟨ A ⟩ g)

  isStuttering : ∀ {a b} → A [ a , b ] → Type ℓa
  isStuttering f = isProgress f → ⊥

module _ {ℓ} where

  -- The lifting argument works for arbitrary tests. Dynamics specializes
  -- it to progress predicates closed under extension on either side.
  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    ProgressPreservationFor : Test A → Test C → Type ℓ
    ProgressPreservationFor isProgressA isProgressC =
      ∀ (x : O.ob) {a} (h : A [ Φ ⟅ x ⟆ , a ]) → isProgressA h →
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        isProgressC (effect f) × isProgressA (Functor.F-hom Φ f)

  module Motion (X : System {ℓ}) (D : Progress X ℓ) where
    open Progress D
    Enabled : Category.ob X → Type ℓ
    Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isProgress f
    Terminal : Category.ob X → Type ℓ
    Terminal x = Enabled x → ⊥

    -- Following a transition from a terminal state still leaves us terminal.
    terminalAfter : ∀ {x y} → X [ x , y ] → Terminal x → Terminal y
    terminalAfter f stop (z , g , adv) =
      stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)
