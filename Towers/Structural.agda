{-
  This module defines structural properties of spans A ← O → C read
  from A to C. Each existence property and its laws are parameterized
  by a modality applied separately to each fiber.
-}
module Towers.Structural where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv
  using (idEquiv; equivCtr)
open import Cubical.HITs.PropositionalTruncation as PT
  using (∣_∣₁; squash₁; ∥_∥₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
  using (isFaithfulG∘F; isFullyFaithfulG∘F; isFullyFaithful→Faithful)
open import Cubical.Categories.Instances.PathPullback
  using (module PathPullback)
import Cubical.Categories.Span as S
open import Cubical.Categories.Functor.Modal using (◯SurjectiveOb; ◯Full)
open import Cubical.Modalities.Family
  using (ModalFamily; propTruncFamily; identityFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation

module Modal (D : ModalFamily) {ℓ} where
 private variable
  A M C : Category ℓ ℓ

 IsTotal : Implementation A C → Type ℓ
 IsTotal I = ◯SurjectiveOb D (View.Φ I)

 total-id : IsTotal (IdImpl A)
 total-id x = Modality.η (ModalFamily.modalityAt D) (x , refl)

 total-compose : (U : Implementation A M) (L : Implementation M C) →
   IsTotal U → IsTotal L → IsTotal (U I⋆ L)
 total-compose = S.ComposeLegs.surjective₁ D

 IsSurjective : Implementation A C → Type ℓ
 IsSurjective I = ◯SurjectiveOb D (View.j I)

 surjective-id : IsSurjective (IdImpl A)
 surjective-id x = Modality.η (ModalFamily.modalityAt D) (x , refl)

 surjective-compose : (U : Implementation A M) (L : Implementation M C) →
   IsSurjective U → IsSurjective L → IsSurjective (U I⋆ L)
 surjective-compose = S.ComposeLegs.surjective₂ D

 IsLocallyTotal : Implementation A C → Type ℓ
 IsLocallyTotal I = ◯Full D (View.Φ I)

 locally-total-id : IsLocallyTotal (IdImpl A)
 locally-total-id x y f = Modality.η (ModalFamily.modalityAt D) (f , refl)

 locally-total-compose : (U : Implementation A M) (L : Implementation M C) →
   IsLocallyTotal U → IsLocallyTotal L → IsLocallyTotal (U I⋆ L)
 locally-total-compose = S.ComposeLegs.full₁ D

 IsFull : Implementation A C → Type ℓ
 IsFull I = ◯Full D (View.j I)

 full-id : IsFull (IdImpl A)
 full-id x y f = Modality.η (ModalFamily.modalityAt D) (f , refl)

 full-compose : (U : Implementation A M) (L : Implementation M C) →
   IsFull U → IsFull L → IsFull (U I⋆ L)
 full-compose = S.ComposeLegs.full₂ D

open Modal propTruncFamily public
open Modal identityFamily public renaming
  ( IsTotal to SplitTotal
  ; total-id to split-total-id
  ; total-compose to split-total-compose
  ; IsSurjective to SplitSurjective
  ; surjective-id to split-surjective-id
  ; surjective-compose to split-surjective-compose
  ; IsLocallyTotal to SplitLocallyTotal
  ; locally-total-id to split-locally-total-id
  ; locally-total-compose to split-locally-total-compose
  ; IsFull to SplitFull
  ; full-id to split-full-id
  ; full-compose to split-full-compose
  )

module _ {ℓ} where
 private variable
  A M C : Category ℓ ℓ

 IsFullyFaithful : Implementation A C → Type ℓ
 IsFullyFaithful I = Functor.isFullyFaithful (View.j I)

 fully-faithful-id : IsFullyFaithful (IdImpl A)
 fully-faithful-id x y = idEquiv _ .snd

 fully-faithful-compose : (U : Implementation A M) (L : Implementation M C) →
   IsFullyFaithful U → IsFullyFaithful L → IsFullyFaithful (U I⋆ L)
 fully-faithful-compose U L hi lo =
   isFullyFaithfulG∘F {F = P.π₂} {G = View.j L}
     (P.fullyFaithful₂ hi) lo
   where module P = PathPullback (View.j U) (View.Φ L)

 IsFaithful : Implementation A C → Type ℓ
 IsFaithful I = Functor.isFaithful (View.j I)

 faithful-id : IsFaithful (IdImpl A)
 faithful-id _ _ _ _ e = e

 faithful-compose : (U : Implementation A M) (L : Implementation M C) →
   IsFaithful U → IsFaithful L → IsFaithful (U I⋆ L)
 faithful-compose U L hi lo =
   isFaithfulG∘F {F = P.π₂} {G = View.j L} (P.faithful₂ hi) lo
   where module P = PathPullback (View.j U) (View.Φ L)

 fullyFaithful→splitFull : (I : Implementation A C) → IsFullyFaithful I →
   SplitFull I
 fullyFaithful→splitFull I h x y = equivCtr (_ , h x y)

 fullyFaithful→faithful : (I : Implementation A C) →
   IsFullyFaithful I → IsFaithful I
 fullyFaithful→faithful I h = isFullyFaithful→Faithful {F = View.j I} h

 forget-choice : (I : Implementation A C) → SplitFull I → IsFull I
 forget-choice I choose x y f = ∣ choose x y f ∣₁

 module Meaning (I : Implementation A C) where
  open View I using (O; Φ; j)
  open Functor

  -- Fullness guarantees existence. The abstract meaning may still depend
  -- on which lift we use. Only agreement after applying Φ is needed.
  IsLocallyInjective = ∀ {x y} (f g : O [ x , y ]) →
    F-hom j f ≡ F-hom j g → F-hom Φ f ≡ F-hom Φ g

  faithful→locallyInjective : isFaithful j → IsLocallyInjective
  faithful→locallyInjective faithful f g p = cong (F-hom Φ) (faithful _ _ f g p)

  -- Keep the observable objects and admit every concrete effect between
  -- their images. Distinct witnesses at the same state remain distinct.
  domain : Category ℓ ℓ
  domain .Category.ob = Category.ob O
  domain .Category.Hom[_,_] x y = C [ j ⟅ x ⟆ , j ⟅ y ⟆ ]
  domain .Category.id = Category.id C
  domain .Category._⋆_ = Category._⋆_ C
  domain .Category.⋆IdL = Category.⋆IdL C
  domain .Category.⋆IdR = Category.⋆IdR C
  domain .Category.⋆Assoc = Category.⋆Assoc C
  domain .Category.isSetHom = Category.isSetHom C

  project : Functor O domain
  project .F-ob x = x
  project .F-hom = F-hom j
  project .F-id = F-id j
  project .F-seq = F-seq j

  module Descent (full : IsFull I) (agree : IsLocallyInjective) where
   module D = Category domain

   interpret : ∀ {x y} → D.Hom[ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]
   interpret {x} {y} f = PT.rec→Set (Category.isSetHom A)
     (λ w → F-hom Φ (w .fst))
     (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))) (full x y f)

   computes : ∀ {x y} (u : O [ x , y ]) →
     interpret {x} {y} (F-hom j u) ≡ F-hom Φ u
   computes {x} {y} u = cong
     (PT.rec→Set (Category.isSetHom A) (λ w → F-hom Φ (w .fst))
       (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))))
     (squash₁ (full x y (F-hom j u)) ∣ u , refl ∣₁)

   meaning : Functor domain A
   meaning .F-ob = F-ob Φ
   meaning .F-hom {x} {y} = interpret {x} {y}
   meaning .F-id {x} = cong (interpret {x} {x}) (sym (F-id j)) ∙
     computes (Category.id O) ∙ F-id Φ
   meaning .F-seq {x} {y} {z} f g = PT.rec2 (Category.isSetHom A _ _)
     (λ { (u , p) (v , q) →
       cong (interpret {x} {z}) (sym (F-seq j u v ∙
         cong₂ (Category._⋆_ C) p q)) ∙
       computes (u ⋆⟨ O ⟩ v) ∙ F-seq Φ u v ∙
       cong₂ (Category._⋆_ A)
         (sym (computes u) ∙ cong (interpret {x} {y}) p)
         (sym (computes v) ∙ cong (interpret {y} {z}) q) })
     (full x y f) (full y z g)

   factor : meaning ∘F project ≡ Φ
   factor = Functor≡ (λ _ → refl) computes

   unique : ∀ {x y} (k : D.Hom[ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]) →
     ((u : O [ x , y ]) → k (F-hom j u) ≡ F-hom Φ u) →
     k ≡ interpret {x} {y}
   unique {x} {y} k law = funExt λ f → PT.rec (Category.isSetHom A _ _)
     (λ { (u , p) → cong k (sym p) ∙ law u ∙ sym (computes u) ∙
        cong (interpret {x} {y}) p }) (full x y f)

  -- Agreement is also necessary for any such interpretation.
  necessary : (k : ∀ {x y} → domain [ x , y ] → A [ Φ ⟅ x ⟆ , Φ ⟅ y ⟆ ]) →
    (∀ {x y} (u : O [ x , y ]) → k {x} {y} (F-hom j u) ≡ F-hom Φ u) →
      IsLocallyInjective
  necessary k law {x} {y} u v p = sym (law u) ∙ cong (k {x} {y}) p ∙ law v

 locally-injective-id : Meaning.IsLocallyInjective (IdImpl A)
 locally-injective-id f g e = e

 -- First use lower agreement, then transport back across the fixed
 -- middle endpoint paths before using upper agreement.
 locally-injective-compose : (U : Implementation A M) (L : Implementation M C) →
   Meaning.IsLocallyInjective U → Meaning.IsLocallyInjective L →
   Meaning.IsLocallyInjective (U I⋆ L)
 locally-injective-compose {M = M} U L hi lo {x} {y}
   ((u , f) , p) ((v , g) , q) e =
   hi u v (sym (fromPathP {A = back} (λ i → p (~ i))) ∙
     cong (transport (λ i → back i)) (lo f g e) ∙
     fromPathP {A = back} (λ i → q (~ i)))
   where
   back = λ i → M [ x .snd (~ i) , y .snd (~ i) ]

 -- Agreement of images ignores multiplicity in the apex.
 module _ (I : Implementation A C) where
  open View I using (O; Φ; j)
  IsInjective = (x y : Category.ob O) → j ⟅ x ⟆ ≡ j ⟅ y ⟆ → Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆
  IsFunctional = (x y : Category.ob O) → Φ ⟅ x ⟆ ≡ Φ ⟅ y ⟆ → j ⟅ x ⟆ ≡ j ⟅ y ⟆
  IsLocallyFunctional = Meaning.IsLocallyInjective (S.converseSpan I)

 injective-id : IsInjective (IdImpl A)
 injective-id _ _ e = e

 functional-id : IsFunctional (IdImpl A)
 functional-id _ _ e = e

 locally-functional-id : IsLocallyFunctional (IdImpl A)
 locally-functional-id _ _ e = e

 module _ (U : Implementation A M) (L : Implementation M C) where
  private UL = U I⋆ L

  injective-compose : IsInjective U → IsInjective L → IsInjective UL
  injective-compose hi lo ((x , u) , p) ((y , v) , q) e =
    hi x y (p ∙ lo u v e ∙ sym q)

  functional-compose : IsFunctional U → IsFunctional L → IsFunctional UL
  functional-compose hi lo ((x , u) , p) ((y , v) , q) e =
    lo u v (sym p ∙ hi x y e ∙ q)

  locally-functional-compose : IsLocallyFunctional U → IsLocallyFunctional L →
    IsLocallyFunctional UL
  locally-functional-compose hi lo {x} {y} ((u , f) , p) ((v , g) , q) e =
    lo f g (sym (fromPathP {A = along} p) ∙
      cong (transport (λ i → along i)) (hi u v e) ∙ fromPathP {A = along} q)
    where along = λ i → M [ x .snd i , y .snd i ]
