{-
  Observability alone need not compose (Counterexamples.MissingLift).
  With a shared simplicity test on the middle computation, strong
  realizability of the lower layer lets it lift the simple suffix
  chosen by the upper layer. The composite of two observable,
  strongly realizable layers has both properties.
-}
module Towers.Observation.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Observation.Base
open import Towers.Observation.Properties

module _ {ℓ} where
  open SimpleComputation

  ObservabilityAndStrongRealizability : (A C : SimpleComputation {ℓ}) →
    Implementation (base A) (base C) → Type ℓ
  ObservabilityAndStrongRealizability A C I =
    Observability I (simple C) × StrongRealizability I (simple A) (simple C)

  observableAndStronglyRealizableDecoration :
    Decoration (Spans ℓ ℓ) base ObservabilityAndStrongRealizability
  observableAndStronglyRealizableDecoration .Decoration.id₁ᴰ A =
    observableId (base A) (simple A) (idSimple A) ,
    stronglyRealizableId (base A) (simple A)

  -- Strong realizability below lifts the simple suffix requested by the upper
  -- layer. Closure lets us append that lift to the lower recovery.
  observableAndStronglyRealizableDecoration .Decoration.comp₁ᴰ A M C {U} {L}
    (ou , cu) (ol , cl) =
    observableCompose U L {simple M} {simple M}
      {simple C} {simple C} {simple C} (λ _ s → s) (composeSimple C) ou ol cl ,
    stronglyRealizableCompose U L {simple A} {simple M} {simple M}
      {simple C} (λ _ s → s) cu cl

  -- Weak realizability alone need not compose. The other two
  -- properties supply the recovery and exact lift at each layer.
  observableAndStronglyRealizableWithPrefixes :
    Decoration (Spans ℓ ℓ) base
      (λ A C I → ObservabilityAndStrongRealizability A C I × WeakRealizability I)
  observableAndStronglyRealizableWithPrefixes .Decoration.id₁ᴰ A =
    observableAndStronglyRealizableDecoration .Decoration.id₁ᴰ A ,
    weaklyRealizableId (base A)
  observableAndStronglyRealizableWithPrefixes .Decoration.comp₁ᴰ A M C {U} {L}
    (upper , pu) (lowerLaws , pl) =
    observableAndStronglyRealizableDecoration .Decoration.comp₁ᴰ A M C {U} {L}
      upper lowerLaws ,
    weaklyRealizableCompose U L {simple M} {simple M} {simple C}
      (λ _ s → s) (upper .fst) (lowerLaws .snd) pu pl
