module Towers.Soundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isPropRetract)
open import Cubical.Functions.Embedding
  using (isEmbedding→Inj; isEmbedding; isEmbedding-∘; isEmbedding→hasPropFibers)
open import Cubical.Foundations.Equiv using (idEquiv; equivCtr; fiber)
open import Cubical.HITs.PropositionalTruncation as PT
  using (∣_∣₁; squash₁; ∥_∥₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
  using (isFaithfulG∘F; isFullyFaithfulG∘F; isFullyFaithful→Faithful)
open import Cubical.Categories.Limits.Pullback.Path using (module PathPullback)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Spans

module _ {ℓ} where
 private variable
  A M C : Category ℓ ℓ

 -- Full faithfulness fixes the observable endpoints. Soundness also
 -- makes the choice of an observable witness over a state unique.
 IsFullyFaithful : S.Span A C ℓ ℓ → Type ℓ
 IsFullyFaithful I = Functor.isFullyFaithful (S.Span.right I)

 IsSound : S.Span A C ℓ ℓ → Type ℓ
 IsSound I = isEmbedding (Functor.F-ob (S.Span.right I)) × IsFullyFaithful I

 fully-faithful-id : IsFullyFaithful (S.idSpan A)
 fully-faithful-id x y = idEquiv _ .snd

 fully-faithful-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsFullyFaithful U → IsFullyFaithful L → IsFullyFaithful (S.composeSpan U L)
 fully-faithful-compose U L hi lo =
   isFullyFaithfulG∘F {F = P.π₂} {G = S.Span.right L}
     (P.fullyFaithful₂ hi) lo
   where module P = PathPullback (S.Span.right U) (S.Span.left L)

 IsFaithful : S.Span A C ℓ ℓ → Type ℓ
 IsFaithful I = Functor.isFaithful (S.Span.right I)

 faithful-id : IsFaithful (S.idSpan A)
 faithful-id _ _ _ _ e = e

 faithful-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsFaithful U → IsFaithful L → IsFaithful (S.composeSpan U L)
 faithful-compose U L hi lo =
   isFaithfulG∘F {F = P.π₂} {G = S.Span.right L} (P.faithful₂ hi) lo
   where module P = PathPullback (S.Span.right U) (S.Span.left L)

 sound-id : IsSound (S.idSpan A)
 sound-id .fst x y = idEquiv _ .snd
 sound-id {A = A} .snd = fully-faithful-id {A = A}

 sound-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsSound U → IsSound L → IsSound (S.composeSpan U L)
 sound-compose U L hi lo =
   isEmbedding-∘ (lo .fst) (P.embedding₂ (hi .fst)) ,
   fully-faithful-compose U L (hi .snd) (lo .snd)
   where module P = PathPullback (S.Span.right U) (S.Span.left L)

 -- Fullness concerns j : O → C. Local totality concerns φ : O → A.
 -- In both cases the two objects of O are fixed before asking for an effect.
 IsFull : S.Span A C ℓ ℓ → Type ℓ
 IsFull I = Functor.isFull (S.Span.right I)

 SplitFull : S.Span A C ℓ ℓ → Type ℓ
 SplitFull I = S.SplitFull (S.Span.right I)

 fullyFaithful→splitFull : (I : S.Span A C ℓ ℓ) → IsFullyFaithful I →
   SplitFull I
 fullyFaithful→splitFull I h x y = equivCtr (_ , h x y)

 fullyFaithful→faithful : (I : S.Span A C ℓ ℓ) →
   IsFullyFaithful I → IsFaithful I
 fullyFaithful→faithful I h = isFullyFaithful→Faithful {F = S.Span.right I} h

 full-id : IsFull (S.idSpan A)
 full-id x y f = ∣ f , refl ∣₁

 full-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsFull U → IsFull L → IsFull (S.composeSpan U L)
 full-compose = S.SpanComposition.lifts₂ S.mere

 split-full-id : SplitFull (S.idSpan A)
 split-full-id x y f = f , refl

 split-full-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   SplitFull U → SplitFull L → SplitFull (S.composeSpan U L)
 split-full-compose = S.SpanComposition.lifts₂ S.split

 forget-choice : (I : S.Span A C ℓ ℓ) → SplitFull I → IsFull I
 forget-choice I choose x y f = ∣ choose x y f ∣₁

 -- In the original full subcategory, j acts by identity on each hom-set.
 module Original
   (I : Impl.Implementation {ℓP = ℓ} {ℓP' = ℓ} {ℓP'' = ℓ} A C) where
  open Impl.Implementation I using (isObservable)

  fullyFaithful : IsFullyFaithful (asSpan I)
  fullyFaithful x y = idEquiv _ .snd

  Unique = (c : Category.ob C) → isProp (isObservable c)

  sound : Unique → IsSound (asSpan I)
  sound unique = (λ _ _ → isEmbeddingFstΣProp unique) , fullyFaithful

  -- The fiber of the projection over c recovers isObservable c.
  unique : IsSound (asSpan I) → Unique
  unique h c = isPropRetract (λ u → (c , u) , refl) recover
    (substRefl {B = isObservable}) (isEmbedding→hasPropFibers (h .fst) c)
    where
    recover : fiber (Functor.F-ob (S.Span.right (asSpan I))) c → isObservable c
    recover ((_ , u) , p) = subst isObservable p u

  lifts : SplitFull (asSpan I)
  lifts = fullyFaithful→splitFull (asSpan I) fullyFaithful

  full : IsFull (asSpan I)
  full = forget-choice (asSpan I) lifts

 module Meaning (I : S.Span A C ℓ ℓ) where
  open S.Span I renaming (apex to O; left to φ; right to j)
  open Functor

  -- Fullness guarantees existence. The abstract meaning may still depend
  -- on which lift we use. Only agreement after applying φ is needed.
  IsLocallyInjective = ∀ {x y} (f g : O [ x , y ]) →
    F-hom j f ≡ F-hom j g → F-hom φ f ≡ F-hom φ g

  faithful→locallyInjective : isFaithful j → IsLocallyInjective
  faithful→locallyInjective faithful f g p = cong (F-hom φ) (faithful _ _ f g p)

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
    (∀ {x y} (u : O [ x , y ]) → k {x} {y} (F-hom j u) ≡ F-hom φ u) →
      IsLocallyInjective
  necessary k law {x} {y} u v p = sym (law u) ∙ cong (k {x} {y}) p ∙ law v

 locally-injective-id : Meaning.IsLocallyInjective (S.idSpan A)
 locally-injective-id f g e = e

 -- First use lower agreement, then transport back across the fixed
 -- middle endpoint paths before using upper agreement.
 locally-injective-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   Meaning.IsLocallyInjective U → Meaning.IsLocallyInjective L →
   Meaning.IsLocallyInjective (S.composeSpan U L)
 locally-injective-compose {M = M} U L hi lo {x} {y}
   ((u , f) , p) ((v , g) , q) e =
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

 IsTotal : S.Span A C ℓ ℓ → Type ℓ
 IsTotal I = S.◯SurjectiveOb S.mere (S.Span.left I)

 total-id : IsTotal (S.idSpan A)
 total-id x = ∣ x , refl ∣₁

 total-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsTotal U → IsTotal L → IsTotal (S.composeSpan U L)
 total-compose = S.SpanComposition.covers₁ S.mere

 SplitTotal : S.Span A C ℓ ℓ → Type ℓ
 SplitTotal I = S.SplitSurjectiveOb (S.Span.left I)

 split-total-id : SplitTotal (S.idSpan A)
 split-total-id x = x , refl

 split-total-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   SplitTotal U → SplitTotal L → SplitTotal (S.composeSpan U L)
 split-total-compose = S.SpanComposition.covers₁ S.split

 IsSurjective : S.Span A C ℓ ℓ → Type ℓ
 IsSurjective I = S.◯SurjectiveOb S.mere (S.Span.right I)

 surjective-id : IsSurjective (S.idSpan A)
 surjective-id x = ∣ x , refl ∣₁

 surjective-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsSurjective U → IsSurjective L → IsSurjective (S.composeSpan U L)
 surjective-compose = S.SpanComposition.covers₂ S.mere

 SplitSurjective : S.Span A C ℓ ℓ → Type ℓ
 SplitSurjective I = S.SplitSurjectiveOb (S.Span.right I)

 split-surjective-id : SplitSurjective (S.idSpan A)
 split-surjective-id x = x , refl

 split-surjective-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   SplitSurjective U → SplitSurjective L → SplitSurjective (S.composeSpan U L)
 split-surjective-compose = S.SpanComposition.covers₂ S.split

 IsLocallyTotal : S.Span A C ℓ ℓ → Type ℓ
 IsLocallyTotal I = S.◯Full S.mere (S.Span.left I)

 locally-total-id : IsLocallyTotal (S.idSpan A)
 locally-total-id _ _ x = ∣ x , refl ∣₁

 locally-total-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   IsLocallyTotal U → IsLocallyTotal L → IsLocallyTotal (S.composeSpan U L)
 locally-total-compose = S.SpanComposition.lifts₁ S.mere

 SplitLocallyTotal : S.Span A C ℓ ℓ → Type ℓ
 SplitLocallyTotal I = S.SplitFull (S.Span.left I)

 split-locally-total-id : SplitLocallyTotal (S.idSpan A)
 split-locally-total-id _ _ x = x , refl

 split-locally-total-compose : (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) →
   SplitLocallyTotal U → SplitLocallyTotal L →
     SplitLocallyTotal (S.composeSpan U L)
 split-locally-total-compose = S.SpanComposition.lifts₁ S.split

 -- Agreement of images ignores multiplicity in the apex.
 module _ (I : S.Span A C ℓ ℓ) where
  open S.Span I renaming (apex to O; left to φ; right to j)
  IsInjective = (x y : Category.ob O) → j ⟅ x ⟆ ≡ j ⟅ y ⟆ → φ ⟅ x ⟆ ≡ φ ⟅ y ⟆
  IsFunctional = (x y : Category.ob O) → φ ⟅ x ⟆ ≡ φ ⟅ y ⟆ → j ⟅ x ⟆ ≡ j ⟅ y ⟆
  IsLocallyFunctional = Meaning.IsLocallyInjective (S.converseSpan I)
  EmbedsAbstractStates = isEmbedding (Functor.F-ob φ)
  FaithfulInterpretation = Functor.isFaithful φ

  sound→injective : IsSound I → IsInjective
  sound→injective h x y e = cong (Functor.F-ob φ)
    (isEmbedding→Inj (h .fst) x y e)

  embedding→functional : EmbedsAbstractStates → IsFunctional
  embedding→functional h x y e = cong (Functor.F-ob j)
    (isEmbedding→Inj h x y e)

  faithful→locallyFunctional : FaithfulInterpretation → IsLocallyFunctional
  faithful→locallyFunctional = Meaning.faithful→locallyInjective
    (S.converseSpan I)

  locallyFunctional→faithful : IsFaithful I → IsLocallyFunctional →
    FaithfulInterpretation
  locallyFunctional→faithful h agree x y f g e = h x y f g (agree f g e)

 injective-id : IsInjective (S.idSpan A)
 injective-id _ _ e = e

 functional-id : IsFunctional (S.idSpan A)
 functional-id _ _ e = e

 locally-functional-id : IsLocallyFunctional (S.idSpan A)
 locally-functional-id _ _ e = e

 module _ (U : S.Span A M ℓ ℓ) (L : S.Span M C ℓ ℓ) where
  private UL = S.composeSpan U L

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
