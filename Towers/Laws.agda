module Towers.Laws where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing

open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; ua-unglue)
open import Cubical.Categories.Instances.FullSubcategory
open import Cubical.WildCat.Base using (WildCat)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 -- Endpoint policies cannot be overwritten by inserting an identity.
 record System : Type (ℓ-suc ℓ) where
  constructor system
  field
   cat : Category ℓ ℓ
   simple : Test cat
 open System

 record Span (A C : System) : Type (ℓ-suc ℓ) where
  constructor span
  field
   dom : Category.ob (cat C) → Type ℓ
   map : Functor (FullSubcategory (cat C) dom) (cat A)
 open Span

 private variable
  W X Y Z : System

 realize : Span X Y → Implementation (cat X) (cat Y)
 realize {X} {Y} s = record { isObservable = dom s ; isSimpleA-hom = simple X
                            ; isSimpleC-hom = simple Y ; Φ = map s }

 forget : Implementation (cat X) (cat Y) → Span X Y
 forget s = span (Impl.Implementation.isObservable s) (Impl.Implementation.Φ s)

 identity : Span X X
 identity = span (λ _ → Unit*) (FullInclusion _ _)

 seq : Span X Y → Span Y Z → Span X Z
 seq f g = forget (realize f I∘ realize g)

 -- Change the representation of observation witnesses pointwise.
 reindex : (s : Span X Y) (D : Category.ob (cat Y) → Type ℓ) →
   (∀ z → D z → dom s z) → Span X Y
 reindex s D e .dom = D
 reindex s D e .map .Functor.F-ob (z , d) = map s ⟅ z , e z d ⟆
 reindex s D e .map .Functor.F-hom {x , a} {y , b} =
   Functor.F-hom (map s) {x , e x a} {y , e y b}
 reindex s D e .map .Functor.F-id {x , a} = Functor.F-id (map s) {x , e x a}
 reindex s D e .map .Functor.F-seq {x , a} {y , b} {z , c} =
   Functor.F-seq (map s) {x , e x a} {y , e y b} {z , e z c}

 change : (s : Span X Y) {D : Category.ob (cat Y) → Type ℓ} →
   (e : ∀ z → D z ≃ dom s z) → reindex s D (λ z → e z .fst) ≡ s
 change s e = (λ i → reindex s (λ z → ua (e z) i) (λ z → ua-unglue (e z) i)) ∙ cong (span _) (Functor≡ (λ _ → refl) (λ _ → refl))

 left : (s : Span X Y) → seq identity s ≡ s
 left s = cong (span _) (Functor≡ (λ _ → refl) (λ _ → refl)) ∙
   change s {D = dom (seq identity s)}
     (λ z → isoToEquiv (iso fst (λ x → x , tt*) (λ _ → refl) (λ _ → refl)))

 right : (s : Span X Y) → seq s identity ≡ s
 right s = cong (span _) (Functor≡ (λ _ → refl) (λ _ → refl)) ∙
   change s {D = dom (seq s identity)}
     (λ z → isoToEquiv (iso snd (λ x → tt* , x) (λ _ → refl) (λ _ → refl)))

 assoc : (f : Span W X) (g : Span X Y) (h : Span Y Z) →
   seq (seq f g) h ≡ seq f (seq g h)
 assoc f g h = cong (span _) (Functor≡ (λ _ → refl) (λ _ → refl)) ∙
   change (seq f (seq g h)) {D = dom (seq (seq f g) h)}
     (λ z → isoToEquiv (iso (λ { (a , b , c) → (a , b) , c })
       (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl)))

 Implementations : WildCat (ℓ-suc ℓ) (ℓ-suc ℓ)
 Implementations .WildCat.ob = System
 Implementations .WildCat.Hom[_,_] = Span
 Implementations .WildCat.id = identity
 Implementations .WildCat._⋆_ = seq
 Implementations .WildCat.⋆IdL = left
 Implementations .WildCat.⋆IdR = right
 Implementations .WildCat.⋆Assoc = assoc
