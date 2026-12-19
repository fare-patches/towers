{-
  Necessary conditions for realize ⊣ observe in the bicategory of spans.
  The unit chooses a round trip. The counit must handle every round
  trip in the other direction, including changes of representative.
  Neither argument uses the triangle identities.
-}
module Towers.Skew.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Map using (SpanMap; SpanIso→SpanMap)
open import Cubical.Categories.Span.Properties using (composeSpanIdL)
open import Cubical.Categories.Span.Inverse using (module Inverse)
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Structural using (Functionality; SplitTotal)
open import Towers.Test

open SkewImplementation
open SpanMap

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  UnitCell : Type ℓ
  UnitCell = SpanMap (idImpl A) (realize I I⋆ observe I)

  CounitCell : Type ℓ
  CounitCell = SpanMap (observe I I⋆ realize I) (idImpl C)

  unit→total : UnitCell → SplitTotal (realize I)
  unit→total η a = (η .map ⟅ a ⟆) .fst .fst , λ i → η .leg₁ i ⟅ a ⟆

  -- Every realization of the observed meaning has the same state.
  returns : CounitCell → (o : O.O.ob) (r : R.O.ob) →
    O.concrete o ≡ R.φ ⟅ r ⟆ → R.concrete r ≡ O.φ ⟅ o ⟆
  returns ε o r p =
    let z = (o , r) , p
    in sym (λ i → ε .leg₂ i ⟅ z ⟆) ∙ (λ i → ε .leg₁ i ⟅ z ⟆)

  cells→functional : UnitCell → CounitCell → Functionality (realize I)
  cells→functional η ε x y p =
    let a = R.φ ⟅ x ⟆
        o = (η .map ⟅ a ⟆) .fst .snd
        q = λ i → η .leg₂ i ⟅ a ⟆
    in returns ε o x q ∙ sym (returns ε o y (q ∙ p))

  -- Allow the reported meaning to advance from the input state.
  UnitLag : Test A → Type ℓ
  UnitLag small = (a : Category.ob A) →
    Σ[ r ∈ R.O.ob ] Σ[ o ∈ O.O.ob ]
      (R.φ ⟅ r ⟆ ≡ a) × (R.concrete r ≡ O.φ ⟅ o ⟆) ×
      (Σ[ f ∈ A [ a , O.concrete o ] ] small f)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedUnitLag : (S : Test A) → (∀ {x} → S (Category.id A {x})) →
    SplitTotal I → UnitLag (aligned I) S
  alignedUnitLag S ids total a with total a
  ... | x , p = x , x , p , refl ,
    subst (λ z → Σ[ f ∈ A [ a , z ] ] S f) (sym p) (Category.id A , ids)

module _ {ℓ} (C : Computation {ℓ}) where
  private
    η = Inverse.inverse (composeSpanIdL (idImpl C))
    ε = SpanIso→SpanMap (composeSpanIdL (idImpl C))

  unitId : UnitCell (aligned (idImpl C))
  unitId .map = η .map
  unitId .leg₁ = η .leg₁
  unitId .leg₂ = η .leg₂

  counitId : CounitCell (aligned (idImpl C))
  counitId .map = ε .map
  counitId .leg₁ = ε .leg₁
  counitId .leg₂ = ε .leg₂

  unitLagId : (S : Test C) → (∀ {x} → S (Category.id C {x})) →
    UnitLag (aligned (idImpl C)) S
  unitLagId S ids = alignedUnitLag (idImpl C) S ids (λ a → a , refl)
