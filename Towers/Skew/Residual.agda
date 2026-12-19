{-
  A transition and a lag share their source. A residual continues from
  the state actually reached. Its target may be beyond the requested
  destination by a tested transition. Branching can prevent such a
  square, so the caller supplies it for this particular transition.
-}
module Towers.Skew.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Forward

open SkewImplementation

module _ {ℓ} (C : Computation {ℓ}) where
  private module C = Category C

  Residual : Test C → ∀ {a x b} → C [ a , x ] → C [ a , b ] → Type ℓ
  Residual Q {a} {x} {b} p f =
    Σ[ y ∈ C.ob ] Σ[ g ∈ C [ x , y ] ] Σ[ q ∈ C [ b , y ] ]
      Q q × (p C.⋆ g ≡ f C.⋆ q)

  residualId : (Q : Test C) → (∀ {b} → Q (C.id {b})) →
    ∀ {a b} (f : C [ a , b ]) → Residual Q C.id f
  residualId Q ids f = _ , f , C.id , ids , C.⋆IdL f ∙ sym (C.⋆IdR f)

-- For an abstract transition use the same square with the spans exchanged.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)
    module C = Category C

  continueAfterLag : {rel : TransitionCorrespondence I} {Q S T : Test C} →
    ComposableTests {C = C} Q S T → ForwardObservation I rel S →
    (r : R.O.ob) {a b : C.ob} (p : C [ a , R.concrete r ]) (f : C [ a , b ]) →
    Residual C Q p f →
    Σ[ o ∈ O.O.ob ] Σ[ g ∈ C [ R.concrete r , O.φ ⟅ o ⟆ ] ]
    Σ[ q ∈ C [ b , O.φ ⟅ o ⟆ ] ] T q × (p C.⋆ g ≡ f C.⋆ q) ×
    (Σ[ h ∈ A [ R.φ ⟅ r ⟆ , O.concrete o ] ] rel r o h g)
  continueAfterLag join report r p f (_ , g , q , sq , e) with report r g
  ... | o , k , sk , h , match =
    o , g C.⋆ k , q C.⋆ k , join q k sq sk ,
    (sym (C.⋆Assoc p g k) ∙ cong (C._⋆ k) e ∙ C.⋆Assoc f q k) , h , match
