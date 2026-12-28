{-
  Realizability and its variants are the ability for the user
  to start from an abstract state and after some acceptable transition slack
  to find a concrete state from which to resume using the concrete computation.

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
module Towers.Straight.Realizability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Category
open import Cubical.Modalities.Family
  using (ModalFamily; identityFamily; propTruncFamily)
open import Towers.Straight.Base
open import Towers.Test

open import Towers.Straight.Return using (module Cross; Returnability; returnabilityId)

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  open StraightImplementation I

  -- From an abstract state, choose a safe point and an admissible
  -- abstract transition to it. Its concrete state lets us resume.
  NextRealization = Cross.Departures I

  -- We choose an abstract transition. Realizability supplies a
  -- concrete run that implements it, allowing some further abstract work.
  -- To execute that run we assume we control how the machine resumes.
  -- It may speculate while we decide, provided it commits no side
  -- effects that would rule out a choice still open to us.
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
                    (I : StraightImplementation A C) where
  open StraightImplementation I

  -- Select abstract requests and constrain their concrete realizations.
  StrongRealizability = Cross.◯Crossability I D

  -- The test designates abstract steps. Their concrete realizations
  -- may be arbitrary transitions.
  StrongStepRealizability : Test A → Type ℓ
  StrongStepRealizability atomic = StrongRealizability atomic (anyTransition C)

  -- The caller can request any abstract transition, including a composite.
  -- There is no restriction on the concrete work used to implement it.
  StrongRealizabilityForAllTransitions : Type ℓ
  StrongRealizabilityForAllTransitions =
    StrongStepRealizability (anyTransition A)

-- The is-prefixed variants assert existence separately for each request.
open ModalStrongRealizability identityFamily public
  using (StrongRealizability; StrongStepRealizability; StrongRealizabilityForAllTransitions)
open ModalStrongRealizability propTruncFamily public using () renaming
  ( StrongRealizability to isStronglyRealizable
  ; StrongStepRealizability to isStrongStepRealizable
  ; StrongRealizabilityForAllTransitions to isStronglyRealizableForAllTransitions
  )

open Category

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  open StraightImplementation I

  -- A request h may start at a state m identified with the abstract
  -- state of x by p. Its realization still ends exactly where h ends.
  liftAlong : {isSimpleA : Test A} {isSimpleC : Test C} →
    StrongRealizability I isSimpleA isSimpleC →
    (x : B .ob) {m z : A .ob} (p : abstractState x ≡ m)
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ q ∈ abstractState y ≡ z ] PathP (λ i → A [ p i , q i ]) (abstractTransition g) h)
  -- Transport the exact realization along p, keeping the target z fixed.
  liftAlong {isSimpleA} {isSimpleC} lifting x {z = z} = J (λ m p →
    (h : A [ m , z ]) → isSimpleA h →
    Σ[ y ∈ B .ob ] Σ[ g ∈ B [ x , y ] ] isSimpleC (concreteTransition g) ×
      (Σ[ q ∈ abstractState y ≡ z ] PathP (λ i → A [ p i , q i ]) (abstractTransition g) h))
    (lifting x)

module _ {ℓ} (X : Computation {ℓ}) where
  -- The identity implements every request that passes P within P.
  strongRealizabilityId : (P : Test X) → StrongRealizability (idImpl X) P P
  -- Use the requested transition and its evidence on both sides.
  strongRealizabilityId P x {y} h sh = y , h , sh , refl , refl

  -- Every designated step has an exact realization in the identity.
  strongStepRealizabilityId : (atomic : Test X) → StrongStepRealizability (idImpl X) atomic
  -- Take that same step. The concrete test accepts every transition.
  strongStepRealizabilityId atomic x {y} h _ = y , h , tt* , refl , refl

  -- The identity can realize any requested prefix.
  weakRealizabilityId : WeakRealizability (idImpl X)
  -- Return immediately after the request.
  weakRealizabilityId = returnabilityId X (anyTransition X) tt*

  -- The identity realizes every transition exactly.
  strongRealizabilityForAllTransitionsId : StrongRealizabilityForAllTransitions (idImpl X)
  -- Use the unrestricted test on both sides.
  strongRealizabilityForAllTransitionsId = strongRealizabilityId (anyTransition X)

module _ {ℓ} {A M C : Computation {ℓ}}
    (U : StraightImplementation A M) (L : StraightImplementation M C) where

  -- Exact realizations compose if the lower layer accepts every
  -- intermediate transition allowed to the upper layer.
  strongRealizabilityCompose :
    {isSimpleA : Test A} {isSimpleMU isSimpleML : Test M} {isSimpleC : Test C} →
    MiddleCompatible {M = M} isSimpleMU isSimpleML →
    StrongRealizability U isSimpleA isSimpleMU →
    StrongRealizability L isSimpleML isSimpleC →
    StrongRealizability (U I⋆ L) isSimpleA isSimpleC
  -- The upper run f determines the intermediate request. Compatibility
  -- makes it admissible below. Use p to align its starting state.
  strongRealizabilityCompose {_} {_} {isSimpleML} {isSimpleC} compat hi lo
    ((x , y) , p) h ph
    with hi x h ph
  ... | u , f , qf , eq
    with liftAlong L {isSimpleML} {isSimpleC} lo y (sym p)
      (StraightImplementation.concreteTransition U f) (compat _ qf)
  ... | v , g , sg , q , e = ((u , v) , sym q) , ((f , g) , λ i → e (~ i)) ,
    sg , eq

  -- Exact steps compose if the lower layer can realize even composite
  -- requests. A single abstract step can take several intermediate steps.
  strongStepRealizabilityCompose : (atomic : Test A) →
    StrongStepRealizability U atomic → StrongRealizabilityForAllTransitions L →
    StrongStepRealizability (U I⋆ L) atomic
  -- The upper layer imposes no test on its result, so the lower
  -- guarantee covers every possible intermediate request.
  strongStepRealizabilityCompose atomic = strongRealizabilityCompose {atomic} (λ _ s → s)

  -- Two layers implementing every transition exactly do so together.
  strongRealizabilityForAllTransitionsCompose : StrongRealizabilityForAllTransitions U →
    StrongRealizabilityForAllTransitions L → StrongRealizabilityForAllTransitions (U I⋆ L)
  -- The unrestricted intermediate tests coincide.
  strongRealizabilityForAllTransitionsCompose = strongRealizabilityCompose (λ _ s → s)
