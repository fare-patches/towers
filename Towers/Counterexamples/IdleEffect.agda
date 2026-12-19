{-
  The concrete computation can record that it was resumed. Recording
  twice has the same effect as recording once. The abstract computation
  is silent. Both triangles hold even though translating its identity
  records an event.
-}
module Towers.Counterexamples.IdleEffect where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_; fst; snd)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
import Cubical.Categories.Span.Base as S
open import Towers.Counterexamples.Fixtures.Effects
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip
open import Towers.Skew.Execution
open import Towers.Skew.Coupled
open import Towers.Test using (Test)

open RoundTrip
open RequestExecution
open Triangles
open RoundTripStructure

private
  logging : SkewImplementation Silent Effects
  logging = aligned (S.span Effects (Constant Effects Silent tt) (𝟙⟨ Effects ⟩))

loggingTrips : RoundTripStructure logging
loggingTrips .unit a .start = tt
loggingTrips .unit a .finish = tt
loggingTrips .unit a .prefix = tt
loggingTrips .unit a .delay = true
loggingTrips .unit a .suffix = tt
loggingTrips .counit .run _ _ _ = false
loggingTrips .counit .before false _ _ = refl
loggingTrips .counit .before true _ _ = refl
loggingTrips .counit .after _ _ _ = refl
loggingTrips .triangles a .realization _ _ = false , refl , refl
loggingTrips .triangles a .observation _ _ = false , refl , refl

idleEffect : ¬ (translate loggingTrips (Category.id Silent {tt})
              ≡ Category.id Effects {tt})
idleEffect p = true≢false (sym p)

-- Require the event even in the initial delay. A silent concrete
-- step can be extended by recording once. A second recording has
-- the same effect, so it fits the same budget.
private
  delayed : RoundTripStructure logging
  delayed .unit a .start = tt
  delayed .unit a .finish = tt
  delayed .unit a .prefix = tt
  delayed .unit a .delay = false
  delayed .unit a .suffix = tt
  delayed .counit = loggingTrips .counit
  delayed .triangles a .realization _ _ = false , refl , refl
  delayed .triangles a .observation _ _ = false , refl , refl

  recorded : Test Effects
  recorded f = f ≡ false

  recordAgain : ∀ f → f ∙ₑ false ≡ false
  recordAgain true = refl
  recordAgain false = refl

observeAfterRecording :
  Coupled.ObserveFromRealizations delayed recorded (λ _ → refl)
observeAfterRecording =
  Coupled.observeByExtension delayed recorded (λ _ → refl) recorded
    (λ _ f → tt , tt , false , refl , recordAgain f)
    (λ _ k _ → recordAgain k)

-- Realizing even the identity must retain the concrete event.
realizationRecords :
  Coupled.realizeRequest delayed (λ _ → Unit) (λ _ → tt)
    {tt} {tt} tt .fst .fst .snd ≡ false
realizationRecords = refl
