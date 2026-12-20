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
module Towers.Skew.Forward where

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
  private
    module R = View (realize I)
    module O = View (observe I)

  -- A correspondence can admit several explanations of a transition, or
  -- none. A switch needs one explanation at the checkpoint it reaches.
  -- r fixes the start and o the finish at both levels. The next
  -- arguments are the proposed abstract explanation h and the
  -- concrete transition f it explains.
  TransitionCorrespondence : Type (ℓ-suc ℓ)
  TransitionCorrespondence = (r : R.O.ob) (o : O.O.ob) →
    A [ R.φ ⟅ r ⟆ , O.concrete o ] →
    C [ R.concrete r , O.φ ⟅ o ⟆ ] → Type ℓ

  -- Every natural observation gives a correspondence by its graph.
  observedEffects : ExcursionThroughConcrete I → TransitionCorrespondence
  observedEffects read r o h f = read .takeHome r o f ≡ h

  -- The caller fixes r and f. Choose a recovery k from its endpoint z
  -- to an observation o. Only k must pass small. Relate h to f ⋆ k.
  ForwardObservation : TransitionCorrespondence → Test C → Type ℓ
  ForwardObservation relates small =
    (r : R.O.ob) {z : Category.ob C} (f : C [ R.concrete r , z ]) →
    Σ[ o ∈ O.O.ob ] Σ[ k ∈ C [ z , O.φ ⟅ o ⟆ ] ] small k ×
    (Σ[ h ∈ A [ R.φ ⟅ r ⟆ , O.concrete o ] ] relates r o h (f ⋆⟨ C ⟩ k))

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  alignedEffects : TransitionCorrespondence (aligned I)
  alignedEffects x y h f = Σ[ g ∈ V.O [ x , y ] ]
    (Functor.F-hom V.φ g ≡ h) × (V.effect g ≡ f)

  alignedForward : {S : Test C} → Observability I S →
    ForwardObservation (aligned I) alignedEffects S
  alignedForward obs x f with obs x f
  ... | y , g , k , sk , p = y , k , sk , Functor.F-hom V.φ g , g , refl , p

  forward→observable : {S : Test C} →
    ForwardObservation (aligned I) alignedEffects S → Observability I S
  forward→observable report x f with report x f
  ... | y , k , sk , _ , g , _ , p = y , g , k , sk , p

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private
    module B = Budgeted U L up down
    module R = View (realize L)
    module O = View (observe L)

  -- The upper layer sees the incoming realization lag, the reported
  -- middle work, then its own observation lag. Only the lags are tested.
  compositeEffects : TransitionCorrespondence B.composite
  compositeEffects (((r , s) , d) , _) (((v , o) , u) , _) h f =
    Σ[ m ∈ M [ R.φ ⟅ s ⟆ , O.concrete v ] ]
      lo s v m f × hi r o h ((d ⋆⟨ M ⟩ m) ⋆⟨ M ⟩ u)

  -- Read the proof from the bottom layer upwards. below extends f
  -- by k and reports m. The starting realization already carries d,
  -- so upper must explain d ⋆ m. It appends u and reports h. The
  -- composite stores u with its observation and returns k to the caller.
  forwardCompose : {S : Test C} →
    ForwardObservation U hi up → ForwardObservation L lo S →
    ForwardObservation B.composite compositeEffects S
  forwardCompose upper below (((r , s) , d) , _) f with below s f
  ... | v , k , sk , m , q with upper r (d ⋆⟨ M ⟩ m)
  ... | o , u , su , h , p = (((v , o) , u) , su) , k , sk , h , m , q , p
