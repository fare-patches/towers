{-
  Completeness lifts a requested abstract transition from a specified
  representative. Each layer chooses its own tests for simplicity.
-}
module Towers.Completeness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

open Category
open Functor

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

  liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
    Completeness isSimpleA isSimpleC →
    (x : O .ob) {m z : A .ob} (p : Φ ⟅ x ⟆ ≡ m)
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] isSimpleC (j .F-hom g) ×
      (Σ[ q ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (Φ .F-hom g) h)
  liftAlong {isSimpleA} {isSimpleC} lifting x {z = z} = J (λ m p →
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] isSimpleC (j .F-hom g) ×
      (Σ[ q ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (Φ .F-hom g) h))
    (lifting x)

module _ {ℓ} (X : System {ℓ}) where
  completeId : (P : Test X) → Completeness (idImpl X) P P
  completeId P x {y} h sh = y , h , sh , refl , refl

  completeAllId : CompletenessForAllTransitions (idImpl X)
  completeAllId = completeId (λ _ → Unit* {ℓ})

module _ {ℓ} {M : System {ℓ}} where
  -- MU and ML are the simplicity tests on M chosen by U and L.
  MiddleCompatible : Test M → Test M → Type ℓ
  MiddleCompatible isSimpleMU isSimpleML =
    ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

module _ {ℓ} {A M C : System {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where

  completeCompose :
    {isSimpleA : Test A} {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Completeness U isSimpleA isSimpleMU →
    Completeness L isSimpleML isSimpleC →
    Completeness (U I⋆ L) isSimpleA isSimpleC
  completeCompose {_} {_} {isSimpleML} {isSimpleC} compat hi lo
    ((x , y) , p) h ph
    with hi x h ph
  ... | u , f , qf , eq
    with liftAlong L {isSimpleML} {isSimpleC} lo y (sym p)
      (View.effect U f) (compat _ qf)
  ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
    sg , eq

  completeAllCompose : CompletenessForAllTransitions U →
    CompletenessForAllTransitions L → CompletenessForAllTransitions (U I⋆ L)
  completeAllCompose = completeCompose (λ _ s → s)
