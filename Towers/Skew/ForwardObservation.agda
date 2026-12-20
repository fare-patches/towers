{-
  After starting from a realization, can we explain an arbitrary
  concrete transition in abstract terms? We may advance a little to
  reach an observation. The explanation must cover everything that
  happened, including that advance. We prove how to combine the
  explanations supplied by two layers.

  Suppose a debugger interrupts an output operation. Finishing the
  operation may emit the last byte. Reporting only the work done
  before the interruption would lose that byte.

  Realizations and observations belong to separate spans. We supply
  a relation saying which transitions across them correspond. For
  an aligned implementation, using the two projections of a single
  witness transition gives precisely ordinary Observability.
-}
module Towers.Skew.ForwardObservation where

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

  -- A correspondence can admit several explanations of a transition, or
  -- none. A switch needs one explanation at the safe point it reaches.
  -- r fixes the start and o the finish at both levels. The next
  -- arguments are the proposed abstract explanation h and the
  -- concrete transition f it explains.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (r : R.ob) (o : O.ob) →
    A [ R.abstractState r , O.abstractState o ] →
    C [ R.concreteState r , O.concreteState o ] → Type ℓ

-- An excursion gives a correspondence by its graph. In either
-- direction the answer must equal the translation of the request.
realizedEffects : ∀ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) →
  ExcursionThroughAbstract I →
  TransitionCorrespondence (reverseSkew I)
realizedEffects I E o r d h = E .takeHome o r h ≡ d

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Exchange the two computations to read a concrete transition.
  observedEffects : ExcursionThroughConcrete I → TransitionCorrespondence I
  observedEffects = realizedEffects (reverseSkew I)

  -- Starting at r, the concrete transition f stops at z. Choose an
  -- observation o reachable by a recovery k passing S. Report h for
  -- the whole transition, including the work done to reach o.
  ObservationAnswer : TransitionCorrespondence I → Test C →
    (r : R.ob) {z : Category.ob C} → C [ R.concreteState r , z ] → Type ℓ
  ObservationAnswer rel S r {z} f =
    Σ[ o ∈ O.ob ] Σ[ k ∈ C [ z , O.concreteState o ] ] S k ×
    (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ]
      rel r o h (f ⋆⟨ C ⟩ k))

  ForwardObservation : TransitionCorrespondence I → Test C → Type ℓ
  ForwardObservation rel S =
    (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    ObservationAnswer rel S r f

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- First lift f to a witness transition g, then read off h.
  alignedEffects : TransitionCorrespondence (aligned I)
  alignedEffects x y h f = Σ[ g ∈ V.O [ x , y ] ]
    (V.effect g ≡ f) × (Functor.F-hom V.φ g ≡ h)

  observability→forwardObservation : {S : Test C} → Observability I S →
    ForwardObservation (aligned I) alignedEffects S
  observability→forwardObservation obs x f with obs x f
  ... | y , g , k , sk , p = y , k , sk , Functor.F-hom V.φ g , g , p , refl

  forwardObservation→observability : {S : Test C} →
    ForwardObservation (aligned I) alignedEffects S → Observability I S
  forwardObservation→observability report x f with report x f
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

  -- The upper layer sees the incoming realization lag, the reported
  -- middle work, then its own observation lag. Only the lags are tested.
  compositeEffects : TransitionCorrespondence B.composite
  compositeEffects (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ R.abstractState s , O.abstractState v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)

  -- Read the proof from the bottom layer upwards. below extends f
  -- by k and reports m. The starting realization already carries d,
  -- so upper must explain d ⋆ m. It appends u and reports h. The
  -- composite stores u with its observation and returns k to the caller.
  forwardObservationCompose : {S : Test C} →
    ForwardObservation U hi up → ForwardObservation L lo S →
    ForwardObservation B.composite compositeEffects S
  forwardObservationCompose upper below (((r , s) , d) , _) f with below s f
  ... | v , k , sk , m , q with upper r (d ⋆⟨ M ⟩ m)
  ... | o , u , su , h , p = (((v , o) , u) , su) , k , sk , h , m , q , p
