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

module _ {ℓ} {Home Away : Computation {ℓ}} (I : SkewImplementation Home Away) where
  open SkewView I

  -- We left by x and return by y. What counts as evidence that h
  -- at home accounts for f away? Both crossings fix states on both
  -- sides, even when those states alone would not identify x or y.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (x : Going.ob) (y : Coming.ob) →
    Home [ Going.homeState x , Coming.homeState y ] →
    Away [ Going.awayState x , Coming.awayState y ] → Type ℓ

  -- An excursion supplies its own test for a correct answer.
  excursionCorrespondence : Excursion I → TransitionCorrespondence
  excursionCorrespondence E x y h f = E .takeHome x y f ≡ h

  -- Q says how short the chosen transition h at home must be.
  -- It applies to the translation of the entire transition d away,
  -- including recovery. Other translations of d may exceed the budget.
  withShortTranslation : TransitionCorrespondence → Test Home → TransitionCorrespondence
  withShortTranslation rel Q x y h d = Q h × rel x y h d

  -- The transition f stops at z while away. Choose a
  -- return y reachable by a recovery k passing S. Report h for
  -- the whole transition, including the work done to reach o.
  Trip : TransitionCorrespondence → Test Away →
    (x : Going.ob) {z : Category.ob Away} → Away [ Going.awayState x , z ] → Type ℓ
  Trip rel S x {z} f =
    Σ[ y ∈ Coming.ob ] Σ[ k ∈ Away [ z , Coming.awayState y ] ] S k ×
    (Σ[ h ∈ Home [ Going.homeState x , Coming.homeState y ] ]
      rel x y h (f ⋆⟨ Away ⟩ k))

  Returnability : TransitionCorrespondence → Test Away → Type ℓ
  Returnability rel S =
    (x : Going.ob) {z : Category.ob Away} (f : Away [ Going.awayState x , z ]) →
    Trip rel S x f

-- After a realization, observation brings us home to the abstract
-- computation. After an observation, realization brings us home
-- to the concrete computation. Only the choice of Home changes.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  observedCorrespondence : ExcursionThroughConcrete I → TransitionCorrespondence I
  observedCorrespondence = excursionCorrespondence I

  realizedCorrespondence : ExcursionThroughAbstract I → TransitionCorrespondence (reverseSkew I)
  realizedCorrespondence = excursionCorrespondence (reverseSkew I)

  Observability : TransitionCorrespondence I → Test C → Type ℓ
  Observability = Returnability I

  Realizability : TransitionCorrespondence (reverseSkew I) → Test A → Type ℓ
  Realizability = Returnability (reverseSkew I)

module _ {ℓ} {Home Away : Computation {ℓ}} (I : Implementation Home Away) where
  private module V = View I

  -- With one shared span, a transition g between witnesses tells us
  -- both what happened away and what to bring home.
  alignedCorrespondence : TransitionCorrespondence (aligned I)
  alignedCorrespondence x y h f = Σ[ g ∈ V.W [ x , y ] ]
    (V.awayTransition g ≡ f) × (V.homeTransition g ≡ h)

  alignedReturnability : {S : Test Away} → Aligned.Returnability I S →
    Returnability (aligned I) alignedCorrespondence S
  alignedReturnability travel x f with travel x f
  ... | y , g , k , sk , p = y , k , sk , V.homeTransition g , g , p , refl

  returnabilityFromAligned : {S : Test Away} →
    Returnability (aligned I) alignedCorrespondence S → Aligned.Returnability I S
  returnabilityFromAligned travel x f with travel x f
  ... | y , k , sk , _ , g , p , _ = y , g , k , sk , p

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedObservability : {S : Test C} → Aligned.Observability I S →
    Observability (aligned I) (alignedCorrespondence I) S
  alignedObservability {S} = alignedReturnability I {S}

  observabilityFromAligned : {S : Test C} →
    Observability (aligned I) (alignedCorrespondence I) S → Aligned.Observability I S
  observabilityFromAligned {S} = returnabilityFromAligned I {S}

  alignedRealizability : {P : Test A} → Aligned.Realizability I P →
    Realizability (aligned I) (alignedCorrespondence (converseSpan I)) P
  alignedRealizability {P} = alignedReturnability (converseSpan I) {P}

  realizabilityFromAligned : {P : Test A} →
    Realizability (aligned I) (alignedCorrespondence (converseSpan I)) P →
    Aligned.Realizability I P
  realizabilityFromAligned {P} = returnabilityFromAligned (converseSpan I) {P}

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
  compositeCorrespondence : TransitionCorrespondence B.composite
  compositeCorrespondence (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ Going.homeState s , Coming.homeState v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)
