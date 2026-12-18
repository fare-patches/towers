{-
  Completeness lifts a requested abstract transition from a specified
  representative. Each layer chooses its own tests for simplicity.
-}
module Towers.Completeness where

open import Cubical.Data.Unit using (Unit*)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

open Category
open Functor

module _ {ℓ} {A C : Category ℓ ℓ} (I : Implementation A C) where
 open View I

 IsComplete : Test A → Test C → Type ℓ
 IsComplete isSimpleA isSimpleC = (x : O.ob) {z : Category.ob A}
   (h : A [ Φ ⟅ x ⟆ , z ]) → isSimpleA h →
   Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] isSimpleC (effect g) ×
     (Σ[ p ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ Φ ⟅ x ⟆ , p i ])
       (Functor.F-hom Φ g) h)

 IsCompleteForAllTransitions =
   IsComplete (λ _ → Unit* {ℓ}) (λ _ → Unit* {ℓ})

 liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
   IsComplete isSimpleA isSimpleC →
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
 complete-id : (P : Test X) → IsComplete (IdImpl X) P P
 complete-id P x {y} h sh = y , h , sh , refl , refl

 complete-all-id : IsCompleteForAllTransitions (IdImpl X)
 complete-all-id = complete-id (λ _ → Unit* {ℓ})

module _ {ℓ} {M : Category ℓ ℓ} where
 -- MU and ML are the simplicity tests on M chosen by U and L.
 MiddleCompatible : Test M → Test M → Type ℓ
 MiddleCompatible isSimpleMU isSimpleML =
   ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

module _ {ℓ} {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C) where

 complete-compose :
   {isSimpleA : Test A} {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
   MiddleCompatible {M = M} isSimpleMU isSimpleML →
   IsComplete U isSimpleA isSimpleMU →
   IsComplete L isSimpleML isSimpleC →
   IsComplete (U I⋆ L) isSimpleA isSimpleC
 complete-compose {_} {_} {isSimpleML} {isSimpleC} compat hi lo
   ((x , y) , p) h ph
   with hi x h ph
 ... | u , f , qf , eq
   with liftAlong L {isSimpleML} {isSimpleC} lo y (sym p)
     (View.effect U f) (compat _ qf)
 ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
   sg , eq

 complete-all-compose : IsCompleteForAllTransitions U →
   IsCompleteForAllTransitions L → IsCompleteForAllTransitions (U I⋆ L)
 complete-all-compose = complete-compose (λ _ s → s)
