{-
  Lift requests along paths and compose complete implementations.
-}
module Towers.Completeness.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base
open import Towers.Observation.Base using (Observability)

open Category
open Functor

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
    Completeness I isSimpleA isSimpleC →
    (x : O .ob) {m z : A .ob} (p : φ ⟅ x ⟆ ≡ m)
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] isSimpleC (j .F-hom g) ×
      (Σ[ q ∈ φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (φ .F-hom g) h)
  liftAlong {isSimpleA} {isSimpleC} lifting x {z = z} = J (λ m p →
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ O .ob ] Σ[ g ∈ O [ x , y ] ] isSimpleC (j .F-hom g) ×
      (Σ[ q ∈ φ ⟅ y ⟆ ≡ z ] PathP (λ i → A [ p i , q i ]) (φ .F-hom g) h))
    (lifting x)

module _ {ℓ} (X : System {ℓ}) where
  completeId : (P : Test X) → Completeness (idImpl X) P P
  completeId P x {y} h sh = y , h , sh , refl , refl

  stepCompleteId : (atomic : Test X) → StepCompleteness (idImpl X) atomic
  stepCompleteId atomic x {y} h _ = y , h , tt* , refl , refl

  backwardLiftId : (P : Test X) → BackwardLifting (idImpl X) P P
  backwardLiftId P x f p = _ , f , p , refl , refl

  prefixCompleteId : PrefixCompleteness (idImpl X)
  prefixCompleteId x {z} h = z , h , Category.id X , sym (X .⋆IdR h)

  completeAllId : CompletenessForAllTransitions (idImpl X)
  completeAllId = completeId (λ _ → Unit* {ℓ})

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

  -- A single abstract step can require a non-atomic middle transition.
  stepCompleteCompose : (atomic : Test A) →
    StepCompleteness U atomic → CompletenessForAllTransitions L →
    StepCompleteness (U I⋆ L) atomic
  stepCompleteCompose atomic = completeCompose {atomic} (λ _ s → s)

  completeAllCompose : CompletenessForAllTransitions U →
    CompletenessForAllTransitions L → CompletenessForAllTransitions (U I⋆ L)
  completeAllCompose = completeCompose (λ _ s → s)

  private
    module VU = View U
    module VL = View L

  backwardLiftCompose : (P : Test A) (Q : Test M) (R : Test C) →
    BackwardLifting U P Q → BackwardLifting L Q R → BackwardLifting (U I⋆ L) P R
  backwardLiftCompose P Q R hi lo ((x , y) , p) f rf with lo y f rf
  ... | v , g , qg , eq with along p (Functor.F-hom VL.φ g) qg
    where
    Goal : (m : Category.ob M) → VU.concrete x ≡ m → Type ℓ
    Goal m r = (t : M [ VL.φ ⟅ v ⟆ , m ]) → Q t →
      Σ[ u ∈ VU.O.ob ] Σ[ h ∈ VU.O.Hom[ u , x ] ]
        P (Functor.F-hom VU.φ h) ×
        (Σ[ q ∈ VU.concrete u ≡ VL.φ ⟅ v ⟆ ]
          PathP (λ i → M [ q i , r i ]) (VU.effect h) t)
    along : ∀ {m} (r : VU.concrete x ≡ m) → Goal m r
    along = J Goal (hi x)
  ... | u , h , ph , q , e = ((u , v) , q) , ((h , g) , e) , ph , eq

  -- The lower layer overshoots by d. Observe d from the upper
  -- endpoint, then lift just the simple recovery suffix s exactly.
  -- Both layers now agree on the middle effect m ⋆ d ⋆ s.
  prefixCompleteCompose :
    {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Observability U isSimpleMU → Completeness L isSimpleML isSimpleC →
    PrefixCompleteness U → PrefixCompleteness L → PrefixCompleteness (U I⋆ L)
  prefixCompleteCompose compat observe liftSuffix hi lo ((x , y) , p) h
    with hi x h
  ... | u , f , k , upper
    with lo y (subst (λ a → M [ a , VU.concrete u ]) p (VU.effect f))
  ... | v , g , d , overshoot with observe u d
  ... | w , r , s , simple , recovery with liftSuffix v s (compat s simple)
  ... | t , l , _ , q , suffix =
    ((w , t) , sym q) , ((f VU.O.⋆ r , g VL.O.⋆ l) , match) ,
    (k ⋆⟨ A ⟩ VU.φ .F-hom r) ,
    (VU.φ .F-seq f r ∙ cong (λ a → a ⋆⟨ A ⟩ VU.φ .F-hom r) upper ∙
     A .⋆Assoc h k (VU.φ .F-hom r))
    where
    m = VU.effect f
    move = subst-filler (λ a → M [ a , VU.concrete u ]) p m

    match : PathP (λ i → M [ p i , q (~ i) ])
      (VU.effect (f VU.O.⋆ r)) (VL.φ .F-hom (g VL.O.⋆ l))
    match =
      (VU.j .F-seq f r ∙ cong (λ a → m ⋆⟨ M ⟩ a) recovery ∙
       sym (M .⋆Assoc m d s))
      ◁ (λ i → (move i ⋆⟨ M ⟩ d) ⋆⟨ M ⟩ suffix (~ i)) ▷
      (cong (λ a → a ⋆⟨ M ⟩ VL.φ .F-hom l) (sym overshoot) ∙
       sym (VL.φ .F-seq g l))
