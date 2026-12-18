module Towers.Fullness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.Equiv using (idEquiv; equivCtr)
open import Cubical.HITs.PropositionalTruncation as PT
  using (∣_∣₁; squash₁; ∥_∥₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
  using (isFullyFaithfulG∘F; isFullyFaithful→Faithful)
open import Cubical.Categories.Limits.Pullback.Path using (module PathPullback)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Spans

module _ {ℓ} where
 private variable
  A M C : Category ℓ ℓ

 -- Every concrete effect has a unique lift at fixed observable
 -- endpoints. Different witnesses over one state are still allowed.
 Sound : S.Span A C ℓ ℓ → Type ℓ
 Sound I = Functor.isFullyFaithful (S.Span.right I)

 sound-id : Sound (S.idSpan A)
 sound-id x y = idEquiv _ .snd

 sound-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   Sound U → Sound L → Sound (S.composeSpan U L)
 sound-compose U L hi lo =
   isFullyFaithfulG∘F {F = P.π₂} {G = S.Span.right L}
     (P.fullyFaithful₂ hi) lo
   where module P = PathPullback (S.Span.right U) (S.Span.left L)

 -- For A ← O → C, fullness concerns j : O → C. Cofullness concerns φ : O → A.
 -- In both cases the two objects of O are fixed before asking for an effect.
 IsFull : S.Span A C ℓ ℓ → Type ℓ
 IsFull I = Functor.isFull (S.Span.right I)

 HasLifts : S.Span A C ℓ ℓ → Type ℓ
 HasLifts I = S.SplitFull (S.Span.right I)

 sound→lifts : (I : S.Span A C ℓ ℓ) → Sound I → HasLifts I
 sound→lifts I h x y = equivCtr (_ , h x y)

 sound→faithful : (I : S.Span A C ℓ ℓ) →
   Sound I → Functor.isFaithful (S.Span.right I)
 sound→faithful I = isFullyFaithful→Faithful {F = S.Span.right I}

 full-id : IsFull (S.idSpan A)
 full-id x y f = ∣ f , refl ∣₁

 full-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsFull U → IsFull L → IsFull (S.composeSpan U L)
 full-compose = S.SpanComposition.lifts₂ S.mere

 lifts-id : HasLifts (S.idSpan A)
 lifts-id x y f = f , refl

 lifts-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   HasLifts U → HasLifts L → HasLifts (S.composeSpan U L)
 lifts-compose = S.SpanComposition.lifts₂ S.split

 forget-choice : (I : S.Span A C ℓ ℓ) → HasLifts I → IsFull I
 forget-choice I choose x y f = ∣ choose x y f ∣₁

 -- In the original full subcategory, j acts by identity on each hom-set.
 module Original
   (I : Impl.Implementation {ℓa = ℓ} {ℓP = ℓ} {ℓP' = ℓ} {ℓP'' = ℓ} A C) where
  sound : Sound (asSpan I)
  sound x y = idEquiv _ .snd

  lifts : HasLifts (asSpan I)
  lifts = sound→lifts (asSpan I) sound

  full : IsFull (asSpan I)
  full = forget-choice (asSpan I) lifts

 module Meaning (I : S.Span A C ℓ ℓ) where
  open S.Span I renaming (apex to O; left to φ; right to j)
  open Functor

  -- Fullness guarantees existence. The abstract meaning may still depend
  -- on which lift we use. Only agreement after applying φ is needed.
  Determined = ∀ {x y} (f g : O [ x , y ]) →
    F-hom j f ≡ F-hom j g → F-hom φ f ≡ F-hom φ g

  faithful→determined : isFaithful j → Determined
  faithful→determined faithful f g p = cong (F-hom φ) (faithful _ _ f g p)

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

  module Descent (full : IsFull I) (agree : Determined) where
   module D = Category domain

   interpret : ∀ {x y} → D.Hom[ x , y ] → A [ φ ⟅ x ⟆ , φ ⟅ y ⟆ ]
   interpret {x} {y} f = PT.rec→Set (Category.isSetHom A)
     (λ w → F-hom φ (w .fst))
     (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))) (full x y f)

   computes : ∀ {x y} (u : O [ x , y ]) →
     interpret {x} {y} (F-hom j u) ≡ F-hom φ u
   computes {x} {y} u = cong
     (PT.rec→Set (Category.isSetHom A) (λ w → F-hom φ (w .fst))
       (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd))))
     (squash₁ (full x y (F-hom j u)) ∣ u , refl ∣₁)

   meaning : Functor domain A
   meaning .F-ob = F-ob φ
   meaning .F-hom {x} {y} = interpret {x} {y}
   meaning .F-id {x} = cong (interpret {x} {x}) (sym (F-id j)) ∙
     computes (Category.id O) ∙ F-id φ
   meaning .F-seq {x} {y} {z} f g = PT.rec2 (Category.isSetHom A _ _)
     (λ { (u , p) (v , q) →
       cong (interpret {x} {z}) (sym (F-seq j u v ∙
         cong₂ (Category._⋆_ C) p q)) ∙
       computes (u ⋆⟨ O ⟩ v) ∙ F-seq φ u v ∙
       cong₂ (Category._⋆_ A)
         (sym (computes u) ∙ cong (interpret {x} {y}) p)
         (sym (computes v) ∙ cong (interpret {y} {z}) q) })
     (full x y f) (full y z g)

   factor : meaning ∘F project ≡ φ
   factor = Functor≡ (λ _ → refl) computes

   unique : ∀ {x y} (k : D.Hom[ x , y ] → A [ φ ⟅ x ⟆ , φ ⟅ y ⟆ ]) →
     ((u : O [ x , y ]) → k (F-hom j u) ≡ F-hom φ u) →
     k ≡ interpret {x} {y}
   unique {x} {y} k law = funExt λ f → PT.rec (Category.isSetHom A _ _)
     (λ { (u , p) → cong k (sym p) ∙ law u ∙ sym (computes u) ∙
        cong (interpret {x} {y}) p }) (full x y f)

  -- Agreement is also necessary for any such interpretation.
  necessary : (k : ∀ {x y} → domain [ x , y ] → A [ φ ⟅ x ⟆ , φ ⟅ y ⟆ ]) →
    (∀ {x y} (u : O [ x , y ]) → k {x} {y} (F-hom j u) ≡ F-hom φ u) → Determined
  necessary k law {x} {y} u v p = sym (law u) ∙ cong (k {x} {y}) p ∙ law v

 determined-id : Meaning.Determined (S.idSpan A)
 determined-id f g e = e

 -- First use lower agreement, then transport back across the fixed
 -- middle endpoint paths before using upper agreement.
 determined-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   Meaning.Determined U → Meaning.Determined L →
   Meaning.Determined (S.composeSpan U L)
 determined-compose {M = M} U L hi lo {x} {y} ((u , f) , p) ((v , g) , q) e =
   hi u v (sym (fromPathP {A = back} (λ i → p (~ i))) ∙
     cong (transport (λ i → back i)) (lo f g e) ∙
     fromPathP {A = back} (λ i → q (~ i)))
   where
   back = λ i → M [ x .snd (~ i) , y .snd (~ i) ]

 -- Fullness admits a direct reading in terms of abstract effects.
 -- The witness includes the correspondence, not just an arbitrary
 -- abstract effect with the right endpoints.
 module Justification (I : S.Span A C ℓ ℓ) where
  open S.Span I renaming (apex to O; left to φ; right to j)
  open Functor

  Justifies = (x y : Category.ob O) (f : C [ j ⟅ x ⟆ , j ⟅ y ⟆ ]) →
    ∥ Σ[ h ∈ A [ φ ⟅ x ⟆ , φ ⟅ y ⟆ ] ] Σ[ u ∈ O [ x , y ] ]
      (F-hom j u ≡ f) × (F-hom φ u ≡ h) ∥₁

  full→justifies : IsFull I → Justifies
  full→justifies full x y f =
    PT.map (λ { (u , p) → F-hom φ u , u , p , refl }) (full x y f)

  justifies→full : Justifies → IsFull I
  justifies→full justify x y f =
    PT.map (λ { (_ , u , p , _) → u , p }) (justify x y f)
