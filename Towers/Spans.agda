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

 extendAlong : {isSimple : Test C} → IsObservable isSimple →
   (x : O .ob) {m z : C .ob} (p : j ⟅ x ⟆ ≡ m) (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k)
 extendAlong {isSimple} ext x {z = z} = J (λ m p → (h : C [ m , z ]) →
   Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] Σ[ k ∈ C [ z , j ⟅ y ⟆ ] ]
     isSimple k × PathP (λ i → C [ p i , j ⟅ y ⟆ ]) (j .F-hom g) (h ⋆⟨ C ⟩ k))
   (ext x)

module _ {ℓ} {C : Category ℓ ℓ} where
 ComposableTests : Test C → Test C → Test C → Type ℓ
 ComposableTests P Q R = ∀ {x y z} (s : C [ x , y ]) (t : C [ y , z ]) →
   P s → Q t → R (s ⋆⟨ C ⟩ t)

 IsClosedUnderComposition : Test C → Type ℓ
 IsClosedUnderComposition S = ComposableTests S S S

module Composition {ℓ} {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C) where
 module H = View U
 module B = View L
 module D = View (U I⋆ L)

 -- MU and ML are the simplicity tests on M chosen by U and L.
 MiddleCompatible : Test M → Test M → Type ℓ
 MiddleCompatible isSimpleMU isSimpleML =
   ∀ {x y} (u : M [ x , y ]) → isSimpleMU u → isSimpleML u

 complete-compose :
   {isSimpleA : Test A} {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
   MiddleCompatible isSimpleMU isSimpleML →
   H.IsComplete isSimpleA isSimpleMU →
   B.IsComplete isSimpleML isSimpleC →
   D.IsComplete isSimpleA isSimpleC
 complete-compose {_} {_} {isSimpleML} {isSimpleC} compat hi lo
   ((x , y) , p) h ph
   with hi x h ph
 ... | u , f , qf , eq
   with liftAlong L {isSimpleML} {isSimpleC} lo y (sym p)
     (H.effect f) (compat _ qf)
 ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
   sg , eq

 -- The first path changes the source, the second changes the target.
 stitch : ∀ {a b c d} (p : a ≡ b) (q : c ≡ d)
  {f : M [ a , c ]} {g : M [ b , c ]} {h : M [ b , d ]} →
  PathP (λ i → M [ p i , c ]) f g →
  PathP (λ i → M [ b , q i ]) g h →
  PathP (λ i → M [ p i , q i ]) f h
 stitch p q {g = g} s t i =
   comp (λ k → M [ p (i ∨ ~ k) , q (i ∧ k) ])
     (λ k → λ { (i = i0) → s (~ k) ; (i = i1) → t k }) g

 -- The concrete suffix first restores lower observability, then
 -- realizes the middle suffix requested by the upper implementation.
 observable-compose :
   {isSimpleMU isSimpleML : Test M} →
   {lowerSuffix liftedSuffix compositeSuffix : Test C} →
   MiddleCompatible isSimpleMU isSimpleML →
   ComposableTests {C = C} lowerSuffix liftedSuffix compositeSuffix →
   H.IsObservable isSimpleMU → B.IsObservable lowerSuffix →
   B.IsComplete isSimpleML liftedSuffix →
   D.IsObservable compositeSuffix
 observable-compose {isSimpleMU} compat combine hi lo lifting ((x , y) , p) f
   with lo y f
 ... | z , g , s , ss , e with extendAlong U {isSimpleMU} hi x p
   (B.Φ .F-hom {y} {z} g)
 ... | u , h , t , qt , a with lifting z t (compat t qt)
 ... | v , k , sk , q , b =
   ((u , v) , sym q) , ((h , g ⋆⟨ B.O ⟩ k) , match) ,
   (s ⋆⟨ C ⟩ B.effect k) , combine s _ ss sk ,
   (B.j .F-seq g k ∙ cong (λ r → r ⋆⟨ C ⟩ B.effect k) e ∙
    C .⋆Assoc f s (B.effect k))
   where
   match : PathP (λ i → M [ p i , q (~ i) ]) (H.effect h)
     (B.Φ .F-hom {y} {v} (g ⋆⟨ B.O ⟩ k))
   match = stitch p (sym q) a
     ((λ i → B.Φ .F-hom {y} {z} g ⋆⟨ M ⟩ b (~ i)) ▷
       sym (B.Φ .F-seq {y} {z} {v} g k))
