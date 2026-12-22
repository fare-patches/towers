{-
  Can you choose an abstract transition and force the concrete computation
  to behave as if that transition were in its past?

  With WeakRealizability, you can, but the computation may have gone
  arbitrarily far beyond that transition by the time you regain control.

  With Realizability, you can also constrain what the abstract computation
  may do in the meantime. For instance, you may allow bookkeeping while
  forbidding further output.

  With StrongRealizability, you can stop exactly at the end of the
  requested abstract transition. You can also constrain the concrete work
  required to realize it. You may restrict this guarantee to certain
  abstract transitions, such as elementary steps.
-}
module Towers.Realizability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Cubical.Modalities.Family
  using (ModalFamily; identityFamily; propTruncFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Implementation
open import Towers.Test

import Towers.Crossability as Cross
open import Towers.Return using (Returnability; returnableId)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I

  -- Exchange Home and Away to return from abstract execution.
  Realizability = Returnability (converseSpan I)

  -- The caller requests a prefix h. We may continue arbitrarily far
  -- beyond it, even producing further output. The bridge must still
  -- account for h followed by the entire continuation.
  WeakRealizability = Realizability (anyTransition A)

  -- Exact realization constrains the concrete work implementing h.
  Realization = Cross.Crossing I

-- Apply the modality to each answer, so a mere lift of each transition
-- does not require choosing a single function that supplies all lifts.
module ModalStrongRealizability (D : ModalFamily) {ℓ} {A C : Computation {ℓ}}
                    (I : Implementation A C) where
  open Implementation I
  open Modality (ModalFamily.modalityAt D {ℓ}) using (◯)

  -- Select source requests and bound their machine implementations.
  StrongRealizability = Cross.◯Crossability I D

  -- The test designates abstract steps. Their concrete realizations
  -- may be arbitrary transitions.
  StrongStepRealizability : Test A → Type ℓ
  StrongStepRealizability atomic = StrongRealizability atomic (anyTransition C)

  StrongRealizabilityForAllTransitions : Type ℓ
  StrongRealizabilityForAllTransitions =
    StrongStepRealizability (anyTransition A)

  -- Can we change representations without doing any abstract work?
  -- Here the caller specifies both bridge states. A realization of
  -- the identity could simply keep the original representation.
  Convertibility : Type ℓ
  Convertibility = (x y : B.ob) (p : abstractState x ≡ abstractState y) →
    ◯ (Σ[ f ∈ B.Hom[ x , y ] ] abstractTransition {x} {y} f ≡
      subst (λ a → A [ abstractState x , a ]) p (Category.id A))

-- StrongRealizability and Convertibility supply witnesses. Their is-prefixed
-- variants assert existence separately for each request.
open ModalStrongRealizability identityFamily public
  using (StrongRealizability; StrongStepRealizability; StrongRealizabilityForAllTransitions
        ; Convertibility)
open ModalStrongRealizability propTruncFamily public using () renaming
  ( StrongRealizability to isStronglyRealizable
  ; StrongStepRealizability to isStrongStepRealizable
  ; StrongRealizabilityForAllTransitions to isStronglyRealizableForAllTransitions
  ; Convertibility to isConvertible
  )

open Category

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
