{-
  A pullback state includes a path between middle states. Move requests
  along this path while retaining the matching path on transitions.
-}
module Towers.Spans where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation

open Category
open Functor

module _ {ℓ} {A C : Category ℓ ℓ} (I : Implementation A C) where
 open View I

 liftAlong : {P : Test A} {Q : Test C} → IsComplete P Q →
   (x : O .ob) {m z : A .ob} (p : Φ ⟅ x ⟆ ≡ m)
   (h : A [ m , z ]) → P h →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Q (j .F-hom g) ×
     (Σ[ q ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (Φ .F-hom g) h)
 liftAlong {P} {Q} lifting x {z = z} = J (λ m p →
   (h : A [ m , z ]) → P h →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Q (j .F-hom g) ×
     (Σ[ q ∈ Φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (Φ .F-hom g) h))
   (lifting x)

 extendAlong : {P : Test C} → IsObservable P →
   (x : O .ob) {m z : C .ob} (p : j ⟅ x ⟆ ≡ m) (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     P k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k)
 extendAlong {P} ext x {z = z} = J (λ m p → (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     P k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k))
   (ext x)

module Composition {ℓ} {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C) where
 module H = View U
 module B = View L
 module D = View (U I⋆ L)

 MiddleCompatible : Test M → Test M → Type ℓ
 MiddleCompatible Q R = ∀ {x y} (u : M [ x , y ]) → Q u → R u

 complete-compose : {P : Test A} {Q R : Test M} {S : Test C} →
   MiddleCompatible Q R → H.IsComplete P Q → B.IsComplete R S →
   D.IsComplete P S
 complete-compose {R = R} {S = S} compat hi lo ((x , y) , p) h ph
   with hi x h ph
 ... | u , f , qf , eq with liftAlong L {R} {S} lo y (sym p)
   (H.effect f) (compat _ qf)
 ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
   sg , eq

 BottomClosed : Test C → Type ℓ
 BottomClosed S = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
   S s → S t → S (s ⋆⟨ C ⟩ t)

 -- The first path changes the source, the second changes the target.
 stitch : ∀ {a b c d} (p : a ≡ b) (q : c ≡ d)
  {f : M [ a , c ]} {g : M [ b , c ]} {h : M [ b , d ]} →
  PathP (λ i → M [ p i , c ]) f g →
  PathP (λ i → M [ b , q i ]) g h →
  PathP (λ i → M [ p i , q i ]) f h
 stitch p q {g = g} s t i =
   comp (λ k → M [ p (i ∨ ~ k) , q (i ∧ k) ])
     (λ k → λ { (i = i0) → s (~ k) ; (i = i1) → t k }) g

 observable-compose : {Q R : Test M} {S : Test C} →
   MiddleCompatible Q R → BottomClosed S →
   H.IsObservable Q → B.IsObservable S → B.IsComplete R S → D.IsObservable S
 observable-compose {Q} compat closed hi lo lifting ((x , y) , p) f
   with lo y f
 ... | z , g , s , ss , e with extendAlong U {Q} hi x p
   (B.Φ .F-hom {y} {z} g)
 ... | u , h , t , qt , a with lifting z t (compat t qt)
 ... | v , k , sk , q , b =
   ((u , v) , sym q) , ((h , g ⋆⟨ B.O ⟩ k) , match) ,
   (s ⋆⟨ C ⟩ B.effect k) , closed s _ ss sk ,
   (B.j .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ B.effect k) e ∙
    C .⋆Assoc f s (B.effect k))
   where
   match : PathP (λ i → M [ p i , q (~ i) ]) (H.effect h)
     (B.Φ .F-hom {y} {v} (g ⋆⟨ B.O ⟩ k))
   match = stitch p (sym q) a
     ((λ i → B.Φ .F-hom {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
       sym (B.Φ .F-seq {y} {z} {v} g k))
