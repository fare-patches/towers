module Towers.Suffix.Properties where

open import Cubical.Data.Sigma
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated using (Decoration)
open import Towers.Test
open import Towers.Completeness.Properties
open import Towers.Observation.Properties
open import Towers.Suffix.Base

module _ {ℓ} where
  open SimpleSystem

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
