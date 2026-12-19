{-
  An observation can first run the concrete computation for a small
  transition. The answer retains the witness at the reached state.
  Lifting the upper delay through the lower observation span allows
  exact matching. A delay alone cannot supply this lift.
-}
module Towers.Skew.Observation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness
open import Towers.Skew.Base
open import Towers.Skew.Lag using (After; now; bind)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private module O = View (converseSpan (observe I))

  TotalObservation : Test C → Type ℓ
  TotalObservation small = (c : Category.ob C) →
    After C small O.ObservationWitness c

module _ {ℓ} (C : Computation {ℓ}) where
  totalObservationId : (S : Test C) → (∀ {x} → S (Category.id C {x})) →
    TotalObservation (aligned (idImpl C)) S
  totalObservationId S ids c = now C S ids (c , refl)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    below = converseSpan (observe L)
    module VL = View below
    module VC = View (converseSpan (observe (composeExact U L)))

  -- The lift must start at the actual lower observation. A lift in
  -- the realization span alone cannot be used here for a skew layer.
  totalObservationCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    Completeness (converseSpan (observe L)) middle second →
    TotalObservation U middle → TotalObservation L first →
    TotalObservation (composeExact U L) combined
  totalObservationCompose {middle} {first} {second} {combined}
    combine lifting hi lo c =
    bind C {S = first} {T = second} {U = combined} combine (lo c) finish
    where
    finish : (z : Category.ob C) → VL.ObservationWitness z →
      After C second VC.ObservationWitness z
    finish z (v , p) with hi (VL.φ ⟅ v ⟆)
    ... | m , d , sd , u , q with lifting v d sd
    ... | w , g , sg , e , _ =
      subst (After C second VC.ObservationWitness) p
        (VL.concrete w , VL.effect g , sg , ((w , u) , e ∙ sym q) , refl)
