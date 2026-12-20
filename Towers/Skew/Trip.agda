{-
  A one-way trip takes us from one computation to the other.
  We know where we started and what we have done so far. Can we
  reach a safe point within budget and account for everything
  we did, including the work of getting there?

  Suppose a debugger interrupts an output operation. Finishing it
  may emit the last byte. The debugger must include that byte in
  its report. In the other direction we might ask the machine to
  realize a source transition. If we advance the source computation
  to reach a safe point, the machine must implement that advance too.

  Trip I starts in the concrete computation at a realization and
  ends at an observation. Trip (reverseSkew I) starts in the abstract
  computation at an observation and ends at a realization. In both
  cases the caller supplies the transition and we choose where to
  switch. An excursion fixes both safe points in advance.

  Trip limits only the extra work to reach the safe point (recovery).
  Skew.BoundedTrips adds input and output tests and proves composition
  for both versions. For an aligned implementation, using transitions
  of the shared span as the correspondence recovers Observability.
-}
module Towers.Skew.Trip where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Observation.Base using (Observability)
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

  -- Impose a budget on the chosen report h. Other explanations of
  -- the same transition may still exceed that budget.
  withReportTest : TransitionCorrespondence I → Test A → TransitionCorrespondence I
  withReportTest rel Q r o h d = Q h × rel r o h d

  -- Starting at r, the concrete transition f stops at z. Choose an
  -- observation o reachable by a recovery k passing S. Report h for
  -- the whole transition, including the work done to reach o.
  TripAnswer : TransitionCorrespondence I → Test C →
    (r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] → Type ℓ
  TripAnswer rel S r {z} f =
    Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k ×
    (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ]
      rel r o h (f ⋆⟨ C ⟩ k))

  Trip : TransitionCorrespondence I → Test C → Type ℓ
  Trip rel S =
    (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    TripAnswer rel S r f

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- First lift f to a witness transition g, then read off h.
  alignedEffects : TransitionCorrespondence (aligned I)
  alignedEffects x y h f = Σ[ g ∈ V.O [ x , y ] ]
    (V.effect g ≡ f) × (Functor.F-hom V.φ g ≡ h)

  observability→trip : {S : Test C} → Observability I S →
    Trip (aligned I) alignedEffects S
  observability→trip obs x f with obs x f
  ... | y , g , k , sk , p = y , k , sk , Functor.F-hom V.φ g , g , p , refl

  trip→observability : {S : Test C} →
    Trip (aligned I) alignedEffects S → Observability I S
  trip→observability report x f with report x f
  ... | y , k , sk , _ , g , p , _ = y , g , k , sk , p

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
