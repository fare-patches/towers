{-
  An implementation of A in C is a span A ← O → C. Neither leg is
  constrained. Structural.IsSound singles out full subcategory inclusions.
-}
module Towers.Implementation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S

private
  variable
    ℓ ℓ' : Level

record Progress (A : Category ℓ ℓ') ℓa :
  Type (ℓ-max (ℓ-suc ℓa) (ℓ-max ℓ ℓ')) where
 field
  isProgress : ∀ {a a'} → A [ a , a' ] → Type ℓa
  idIsNotProgress : ∀ {a} → isProgress (Category.id A {a}) → ⊥
  transˡ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
             → isProgress g → isProgress (f ⋆⟨ A ⟩ g)
  transʳ : ∀ {a a' a''} → (f : A [ a , a' ]) (g : A [ a' , a'' ])
             → isProgress f → isProgress (f ⋆⟨ A ⟩ g)

 isStuttering : ∀ {a b} → A [ a , b ] → Type ℓa
 isStuttering f = isProgress f → ⊥

-- Each property chooses its own tests on transitions.
TransitionTest : Category ℓ ℓ' → (p : Level) →
  Type (ℓ-max (ℓ-max ℓ ℓ') (ℓ-suc p))
TransitionTest C p = ∀ {x y} → C [ x , y ] → Type p

Test : Category ℓ ℓ → Type (ℓ-suc ℓ)
Test {ℓ} C = TransitionTest C ℓ

module _ {ℓ} where
 System = Category ℓ ℓ

 Implementation : System → System → Type (ℓ-suc ℓ)
 Implementation A C = S.Span A C ℓ ℓ

 private variable
  A M C : System

 IdImpl : (A : System) → Implementation A A
 IdImpl = S.idSpan

 _I⋆_ : Implementation A M → Implementation M C → Implementation A C
 _I⋆_ = S.composeSpan

 -- Exchanging the legs exchanges completeness and forward lifting,
 -- and exchanges prefix completeness and observability.
 module Legs {E X Y : System} (F : Functor E X) (G : Functor E Y) where
  open Functor
  open Category

  Transfer : Test X → Test Y → Type ℓ
  Transfer P Q = (x : E .ob) {z : X .ob} (h : X [ F ⟅ x ⟆ , z ]) → P h →
    Σ[ y ∈ E .ob ] Σ[ g ∈ E [ x , y ] ] Q (G .F-hom g) ×
      (Σ[ p ∈ F ⟅ y ⟆ ≡ z ] PathP (λ i → X [ F ⟅ x ⟆ , p i ]) (F .F-hom g) h)

  ExtendAt : Test X → E .ob → Type ℓ
  ExtendAt P x = {z : X .ob} (h : X [ F ⟅ x ⟆ , z ]) →
    Σ[ y ∈ E .ob ] Σ[ g ∈ E [ x , y ] ] Σ[ k ∈ X [ z , F ⟅ y ⟆ ] ]
      P k × (F .F-hom g ≡ (h ⋆⟨ X ⟩ k))

  Extend : Test X → Type ℓ
  Extend P = (x : E .ob) → ExtendAt P x

 module View {A C : System} (I : Implementation A C) where
  open S.Span I public renaming (apex to O; left to Φ; right to j)
  module O = Category O
  concrete = Functor.F-ob j

  effect : ∀ {x y} → O [ x , y ] → C [ concrete x , concrete y ]
  effect = Functor.F-hom j

  -- A witness retains the apex object and its path to the given state.
  isObservable : Category.ob C → Type ℓ
  isObservable = fiber concrete
  IsComplete = Legs.Transfer Φ j
  IsObservable = Legs.Extend j Φ
  IsPrefixComplete = Legs.Extend Φ j
  Forward : Test A → Test C → Type ℓ
  Forward P Q = Legs.Transfer j Φ Q P
