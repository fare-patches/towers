{-
  Lift transitions along paths and compose strongly realizable implementations.
-}
module Towers.Realizability.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability.Base
open import Towers.Observation.Base using (Observability)

open Category
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open View I

  liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
    StrongRealizability I isSimpleA isSimpleC →
    (x : W .ob) {m z : A .ob} (p : homeState x ≡ m)
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ W .ob ] Σ[ g ∈ W [ x , y ] ] isSimpleC (awayTransition g) ×
      (Σ[ q ∈ homeState y ≡ z ] PathP (λ i → A [ p i , q i ]) (homeTransition g) h)
  liftAlong {isSimpleA} {isSimpleC} lifting x {z = z} = J (λ m p →
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ W .ob ] Σ[ g ∈ W [ x , y ] ] isSimpleC (awayTransition g) ×
      (Σ[ q ∈ homeState y ≡ z ] PathP (λ i → A [ p i , q i ]) (homeTransition g) h))
    (lifting x)

module _ {ℓ} (X : Computation {ℓ}) where
  stronglyRealizableId : (P : Test X) → StrongRealizability (idImpl X) P P
  stronglyRealizableId P x {y} h sh = y , h , sh , refl , refl

  strongStepRealizableId : (atomic : Test X) → StrongStepRealizability (idImpl X) atomic
  strongStepRealizableId atomic x {y} h _ = y , h , tt* , refl , refl

  weaklyRealizableId : WeakRealizability (idImpl X)
  weaklyRealizableId x {z} h = z , h , Category.id X , sym (X .⋆IdR h)

  stronglyRealizableAllId : StrongRealizabilityForAllTransitions (idImpl X)
  stronglyRealizableAllId = stronglyRealizableId (λ _ → Unit* {ℓ})

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : Implementation A M) (L : Implementation M C) where

  stronglyRealizableCompose :
    {isSimpleA : Test A} {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    StrongRealizability U isSimpleA isSimpleMU →
    StrongRealizability L isSimpleML isSimpleC →
    StrongRealizability (U I⋆ L) isSimpleA isSimpleC
  stronglyRealizableCompose {_} {_} {isSimpleML} {isSimpleC} compat hi lo
    ((x , y) , p) h ph
    with hi x h ph
  ... | u , f , qf , eq
    with liftAlong L {isSimpleML} {isSimpleC} lo y (sym p)
      (View.awayTransition U f) (compat _ qf)
  ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
    sg , eq

  -- A single abstract step can require a non-atomic middle transition.
  strongStepRealizableCompose : (atomic : Test A) →
    StrongStepRealizability U atomic → StrongRealizabilityForAllTransitions L →
    StrongStepRealizability (U I⋆ L) atomic
  strongStepRealizableCompose atomic = stronglyRealizableCompose {atomic} (λ _ s → s)

  stronglyRealizableAllCompose : StrongRealizabilityForAllTransitions U →
    StrongRealizabilityForAllTransitions L → StrongRealizabilityForAllTransitions (U I⋆ L)
  stronglyRealizableAllCompose = stronglyRealizableCompose (λ _ s → s)

  private
    module VU = View U
    module VL = View L

  -- The lower layer overshoots by d. Observe d from the upper
  -- endpoint, then lift just the simple recovery suffix s exactly.
  -- Both layers now agree on the middle transition m ⋆ d ⋆ s.
  weaklyRealizableCompose :
    {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    Observability U isSimpleMU → StrongRealizability L isSimpleML isSimpleC →
    WeakRealizability U → WeakRealizability L → WeakRealizability (U I⋆ L)
  weaklyRealizableCompose compat observe liftSuffix hi lo ((x , y) , p) h
    with hi x h
  ... | u , f , k , upper
    with lo y (subst (λ a → M [ a , VU.awayState u ]) p (VU.awayTransition f))
  ... | v , g , d , overshoot with observe u d
  ... | w , r , s , simple , recovery with liftSuffix v s (compat s simple)
  ... | t , l , _ , q , suffix =
    ((w , t) , sym q) , ((f VU.W.⋆ r , g VL.W.⋆ l) , match) ,
    (k ⋆⟨ A ⟩ VU.homeTransition r) ,
    (VU.homeLeg .F-seq f r ∙ cong (λ a → a ⋆⟨ A ⟩ VU.homeTransition r) upper ∙
     A .⋆Assoc h k (VU.homeTransition r))
    where
    m = VU.awayTransition f
    move = subst-filler (λ a → M [ a , VU.awayState u ]) p m

    match : PathP (λ i → M [ p i , q (~ i) ])
      (VU.awayTransition (f VU.W.⋆ r)) (VL.homeTransition (g VL.W.⋆ l))
    match =
      (VU.awayLeg .F-seq f r ∙ cong (λ a → m ⋆⟨ M ⟩ a) recovery ∙
       sym (M .⋆Assoc m d s))
      ◁ (λ i → (move i ⋆⟨ M ⟩ d) ⋆⟨ M ⟩ suffix (~ i)) ▷
      (cong (λ a → a ⋆⟨ M ⟩ VL.homeTransition l) (sym overshoot) ∙
       sym (VL.homeLeg .F-seq g l))
