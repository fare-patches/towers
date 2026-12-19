{-
  These formulations follow the thesis diagrams where their hypotheses
  differ from the prose. Transition tests are explicit parameters.
-}
module Towers.Diagrams.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*; Unit*)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Progress.Base using (Progress)
open import Towers.Completeness.Base
open import Towers.Liveness.Bounds.Base
open import Towers.Liveness.Base

module _ {ℓ} where

  -- Literal versions of the diagrams with tests supplied separately.
  module Diagrams {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    -- step-completeness asks for an A₁ step but permits any C effect.
    StepCompleteness : Test A → Type ℓ
    StepCompleteness atomic = Completeness I atomic (λ _ → Unit* {ℓ})

    BackwardLifting : Test A → Test C → Type ℓ
    BackwardLifting P Q = (z : O.ob) {x : Category.ob C}
      (f : C [ x , concrete z ]) → Q f →
      Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ y , z ] ] P (Functor.F-hom φ g) ×
        (Σ[ p ∈ concrete y ≡ x ]
          PathP (λ i → C [ p i , concrete z ]) (effect g) f)

    -- Measure the total effect of a segment of progressing steps.
    MeasuredStrongLiveness :
      Progress A ℓ → Progress C ℓ → Progress C ℓ → Type ℓ
    MeasuredStrongLiveness P Q S = (x : O.ob) {n : ℕ} {y : Category.ob C}
      {f : C [ concrete x , y ]}
      (s : Count.Segment C S (concrete x) n f) → Progress.isProgress Q f →
      Hit I P x (Count.At C S (concrete x) s)
