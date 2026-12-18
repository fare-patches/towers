{-
  Equip each system with a test for simple transitions. The same test
  on the middle system governs both upper recovery and lower lifting.
-}
module Towers.Suffix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Implementation
open import Towers.Completeness
open import Towers.Observation

module _ {ℓ} where

  -- Simplicity witnesses need not be unique. For proposition-valued tests
  -- these are precisely the closure laws of a wide subcategory.
  record SimpleSystem : Type (ℓ-suc ℓ) where
    no-eta-equality
    field
      base : System {ℓ}
      simple : Test base
      ids : ∀ {x} → simple (Category.id base {x})
      closed : ClosureUnderComposition {C = base} simple
  open SimpleSystem

  ObservabilityAndCompleteness : (A C : SimpleSystem) →
    Implementation (base A) (base C) → Type ℓ
  ObservabilityAndCompleteness A C I =
    Observability I (simple C) × Completeness I (simple A) (simple C)

  observableAndComplete :
    Decoration (Spans ℓ ℓ) base ObservabilityAndCompleteness
  observableAndComplete .Decoration.id₁ᴰ A =
    observableId (base A) (simple A) (ids A) ,
    completeId (base A) (simple A)

  -- Lower completeness lifts the simple suffix requested by the upper
  -- layer. Closure lets us append that lift to the lower recovery.
  observableAndComplete .Decoration.comp₁ᴰ A M C {U} {L} (ou , cu) (ol , cl) =
    observableCompose U L {simple M} {simple M}
      {simple C} {simple C} {simple C} (λ _ s → s) (closed C) ou ol cl ,
    completeCompose U L {simple A} {simple M} {simple M}
      {simple C} (λ _ s → s) cu cl

  ObservableImplementations =
    homotopyCategory (decorated (Spans ℓ ℓ) base observableAndComplete)
