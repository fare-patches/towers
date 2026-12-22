{-
  Lift transitions along paths and compose strongly realizable implementations.
-}
module Towers.Realizability.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt*)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability.Base
open import Towers.Return using (Observability; WeakRealizability; returnableId)

open Category
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
    StrongRealizability I isSimpleA isSimpleC →
    (x : B .ob) {m z : A .ob} (p : abstractState x ≡ m)
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ q ∈ abstractState y ≡ z ] PathP (λ i → A [ p i , q i ]) (abstractTransition g) h)
  liftAlong {isSimpleA} {isSimpleC} lifting x {z = z} = J (λ m p →
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ q ∈ abstractState y ≡ z ] PathP (λ i → A [ p i , q i ]) (abstractTransition g) h))
    (lifting x)

module _ {ℓ} (X : Computation {ℓ}) where
  stronglyRealizableId : (P : Test X) → StrongRealizability (idImpl X) P P
  stronglyRealizableId P x {y} h sh = y , h , sh , refl , refl

  strongStepRealizableId : (atomic : Test X) → StrongStepRealizability (idImpl X) atomic
  strongStepRealizableId atomic x {y} h _ = y , h , tt* , refl , refl

  weaklyRealizableId : WeakRealizability (idImpl X)
  weaklyRealizableId = returnableId X (anyTransition X) tt*

  stronglyRealizableAllId : StrongRealizabilityForAllTransitions (idImpl X)
  stronglyRealizableAllId = stronglyRealizableId (anyTransition X)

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
      (Implementation.concreteTransition U f) (compat _ qf)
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
    module VU = Implementation U
    module VL = Implementation L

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
  ... | u , f , k , _ , upper
    with lo y (subst (λ a → M [ a , VU.concreteState u ]) p (VU.concreteTransition f))
  ... | v , g , d , _ , overshoot with observe u d
  ... | w , r , s , simple , recovery with liftSuffix v s (compat s simple)
  ... | t , l , _ , q , suffix =
    ((w , t) , sym q) , ((f VU.B.⋆ r , g VL.B.⋆ l) , match) ,
    (k ⋆⟨ A ⟩ VU.abstractTransition r) , tt* ,
    (VU.abstractLeg .F-seq f r ∙ cong (λ a → a ⋆⟨ A ⟩ VU.abstractTransition r) upper ∙
     A .⋆Assoc h k (VU.abstractTransition r))
    where
    m = VU.concreteTransition f
    move = subst-filler (λ a → M [ a , VU.concreteState u ]) p m

    match : PathP (λ i → M [ p i , q (~ i) ])
      (VU.concreteTransition (f VU.B.⋆ r)) (VL.abstractTransition (g VL.B.⋆ l))
    match =
      (VU.concreteLeg .F-seq f r ∙ cong (λ a → m ⋆⟨ M ⟩ a) recovery ∙
       sym (M .⋆Assoc m d s))
      ◁ (λ i → (move i ⋆⟨ M ⟩ d) ⋆⟨ M ⟩ suffix (~ i)) ▷
      (cong (λ a → a ⋆⟨ M ⟩ VL.abstractTransition l) (sym overshoot) ∙
       sym (VL.abstractLeg .F-seq g l))
