{-
  Observability alone need not compose (Counterexamples.MissingLift).
  With a shared simplicity test on the middle computation, completeness of
  the lower layer lets it lift the simple suffix chosen by the upper
  layer. The composite is again observable and complete.
-}
module Towers.Observation.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness
open import Towers.Observation.Base
open import Towers.Observation.Properties

module _ {ℓ} where
  open SimpleComputation

  ObservabilityAndCompleteness : (A C : SimpleComputation {ℓ}) →
    Implementation (base A) (base C) → Type ℓ
  ObservabilityAndCompleteness A C I =
    Observability I (simple C) × Completeness I (simple A) (simple C)

  observableAndCompleteDecoration :
    Decoration (Spans ℓ ℓ) base ObservabilityAndCompleteness
  observableAndCompleteDecoration .Decoration.id₁ᴰ A =
    observableId (base A) (simple A) (idSimple A) ,
    completeId (base A) (simple A)

  -- Lower completeness lifts the simple suffix requested by the upper
  -- layer. Closure lets us append that lift to the lower recovery.
  observableAndCompleteDecoration .Decoration.comp₁ᴰ A M C {U} {L}
    (ou , cu) (ol , cl) =
    observableCompose U L {simple M} {simple M}
      {simple C} {simple C} {simple C} (λ _ s → s) (composeSimple C) ou ol cl ,
    completeCompose U L {simple A} {simple M} {simple M}
      {simple C} (λ _ s → s) cu cl

  -- Prefix completeness alone need not compose. The other two
  -- properties supply the recovery and exact lift at each layer.
  observableAndCompleteWithPrefixes :
    Decoration (Spans ℓ ℓ) base
      (λ A C I → ObservabilityAndCompleteness A C I × PrefixCompleteness I)
  observableAndCompleteWithPrefixes .Decoration.id₁ᴰ A =
    observableAndCompleteDecoration .Decoration.id₁ᴰ A ,
    prefixCompleteId (base A)
  observableAndCompleteWithPrefixes .Decoration.comp₁ᴰ A M C {U} {L}
    (upper , pu) (lowerLaws , pl) =
    observableAndCompleteDecoration .Decoration.comp₁ᴰ A M C {U} {L}
      upper lowerLaws ,
    prefixCompleteCompose U L {simple M} {simple M} {simple C}
      (λ _ s → s) (upper .fst) (lowerLaws .snd) pu pl
