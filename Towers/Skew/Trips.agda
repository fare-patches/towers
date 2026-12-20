{-
  We have switched to another computation and taken some steps there.
  Can we always get back? We may need to advance to a safe point
  first. We must account for everything we did while away, including
  that last advance.

  Suppose a debugger interrupts an output operation. Finishing it
  may emit the last byte. The debugger must include that byte in
  its report. In the other direction, if we advance the abstract
  computation to reach a safe point where we can resume, the
  concrete computation must implement that advance too.

  A Trip answers one request. Returnability supplies a Trip for
  every starting witness and every transition from there. After a
  realization we return by observation (Observability). After an
  observation we return by realization (Realizability). The starting
  witness is given. We choose the return witness. An excursion fixes
  both in advance.

  Only the extra work to reach a safe point must pass the recovery
  test. BoundedTrips adds input and output tests and proves composition.
-}
module Towers.Skew.Trips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
import Towers.Observation.Base as Aligned
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation
open Excursion using (takeHome)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- rel r o h f says what counts as evidence that the concrete
  -- transition f implements the abstract transition h, given the
  -- initial realization r and the final observation o. A trip must
  -- supply one such pair of h and evidence at the observation it
  -- chooses. Soundness asks for exactly one pair for every r, o, f.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (r : R.ob) (o : O.ob) →
    A [ R.abstractState r , O.abstractState o ] →
    C [ R.concreteState r , O.concreteState o ] → Type ℓ

-- Given an excursion E, the concrete answer d must be exactly
-- what E returns for the abstract request h between o and r.
realizedEffects : ∀ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) →
  ExcursionThroughAbstract I →
  TransitionCorrespondence (reverseSkew I)
realizedEffects I E o r d h = E .takeHome o r h ≡ d

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Exchange the two computations to read a concrete transition.
  observedEffects : ExcursionThroughConcrete I → TransitionCorrespondence I
  observedEffects = realizedEffects (reverseSkew I)

  -- Q says how short the chosen transition h at home must be.
  -- It applies to the translation of the entire transition d away,
  -- including recovery. Other translations of d may exceed the budget.
  withShortTranslation : TransitionCorrespondence I → Test A → TransitionCorrespondence I
  withShortTranslation rel Q r o h d = Q h × rel r o h d

  -- Starting at r, the concrete transition f stops at z. Choose an
  -- observation o reachable by a recovery k passing S. Report h for
  -- the whole transition, including the work done to reach o.
  Trip : TransitionCorrespondence I → Test C →
    (r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] → Type ℓ
  Trip rel S r {z} f =
    Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k ×
    (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ]
      rel r o h (f ⋆⟨ C ⟩ k))

  Returnability : TransitionCorrespondence I → Test C → Type ℓ
  Returnability rel S =
    (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    Trip rel S r f

  -- The recovery test applies to the computation we are leaving.
  Observability : TransitionCorrespondence I → Test C → Type ℓ
  Observability = Returnability

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  Realizability : TransitionCorrespondence (reverseSkew I) → Test A → Type ℓ
  Realizability = Returnability (reverseSkew I)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- First lift f to a witness transition g, then read off h.
  alignedEffects : TransitionCorrespondence (aligned I)
  alignedEffects x y h f = Σ[ g ∈ V.O [ x , y ] ]
    (V.effect g ≡ f) × (Functor.F-hom V.φ g ≡ h)

  alignedObservability : {S : Test C} → Aligned.Observability I S →
    Observability (aligned I) alignedEffects S
  alignedObservability obs x f with obs x f
  ... | y , g , k , sk , p = y , k , sk , Functor.F-hom V.φ g , g , p , refl

  observabilityFromAligned : {S : Test C} →
    Observability (aligned I) alignedEffects S → Aligned.Observability I S
  observabilityFromAligned report x f with report x f
  ... | y , k , sk , _ , g , p , _ = y , g , k , sk , p

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  -- Exchange the legs of the shared span to reuse both proofs.
  alignedRealizability : {P : Test A} → Aligned.Realizability I P →
    Realizability (aligned I) (alignedEffects (converseSpan I)) P
  alignedRealizability {P} = alignedObservability (converseSpan I) {P}

  realizabilityFromAligned : {P : Test A} →
    Realizability (aligned I) (alignedEffects (converseSpan I)) P →
    Aligned.Realizability I P
  realizabilityFromAligned {P} = observabilityFromAligned (converseSpan I) {P}

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private
    module B = Budgeted U L up down
    open SkewView L

  -- At realization the upper layer leaves us at r. The lag d
  -- advances the middle computation to the state realized by s.
  -- Below, lo accounts for f by a middle transition m from s to v.
  -- The lag u takes us from what v reports to what o can observe.
  -- Above, hi must account for all three parts together by h.
  compositeEffects : TransitionCorrespondence B.composite
  compositeEffects (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ R.abstractState s , O.abstractState v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)
