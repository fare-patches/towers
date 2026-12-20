{-
  A concrete flag can only be set. Observation accepts both states.
  Realization always produces the initialized state. Setting the flag
  permits resumption.
-}
module Towers.Examples.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Skew.Base
open import Towers.Skew.Forward
open import Towers.Skew.Discrepancy
open import Towers.Implementation
open import Towers.Completeness.Properties using (prefixCompleteId)
open import Towers.Observation.Properties using (observableId)
open import Towers.Test using (Test)
open import Towers.Skew.Resumption
open import Towers.Skew.Excursion using (ExcursionThroughAbstract)
open import Towers.Skew.Totality
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.Fixtures.Effects using (Silent)

private
  open SkewImplementation

  flag : SkewImplementation Silent Bottom
  flag .realize .S.Span.apex = Silent
  flag .realize .S.Span.left = 𝟙⟨ Silent ⟩
  flag .realize .S.Span.right .Functor.F-ob _ = true
  flag .realize .S.Span.right .Functor.F-hom _ _ = tt
  flag .realize .S.Span.right .Functor.F-id = refl
  flag .realize .S.Span.right .Functor.F-seq _ _ = refl
  flag .observe .S.Span.apex = Bottom
  flag .observe .S.Span.left = 𝟙⟨ Bottom ⟩
  flag .observe .S.Span.right .Functor.F-ob _ = tt
  flag .observe .S.Span.right .Functor.F-hom _ = tt
  flag .observe .S.Span.right .Functor.F-id = refl
  flag .observe .S.Span.right .Functor.F-seq _ _ = refl

  -- Every realization sets the flag, regardless of the initial state.
  initialize : ExcursionThroughAbstract flag
  initialize .ExcursionThroughAbstract.realizeTransition _ _ _ _ = tt
  initialize .ExcursionThroughAbstract.before _ _ _ = refl
  initialize .ExcursionThroughAbstract.after _ _ _ = refl

observeNow : TotalObservation flag (λ _ → Unit)
observeNow c = c , (λ x → x) , tt , c , refl

resume : Resumption flag (λ _ → Unit)
resume = resumeByRealization flag initialize (λ _ → Unit)
  (λ _ → tt , refl) (λ _ _ _ → tt)

-- An irreversible abstract prefix. The realization sets the flag
-- before reporting it. There is no suffix back to false.
private
  flags = idImpl Bottom
  anyStep : Test Bottom
  anyStep _ = Unit

  setFlag : DirectPrefix flags anyStep false
  setFlag = true , (λ _ → tt) , tt

  report = alignedForward flags {anyStep} (observableId Bottom anyStep tt)
  check = boundedReturn (aligned flags) {alignedEffects flags} {anyStep}
    {anyStep} report (λ _ _ _ _ _ _ → tt)

reportsSetFlag : View.concrete (observe (aligned flags))
  (check (setFlag .fst) .fst) ≡ true
reportsSetFlag = refl

-- Resume at false and take the irreversible step to true.
resumeSetsFlag :
  resumePrefix (aligned flags) {anyStep} (alignedResumption flags anyStep tt)
    (prefixCompleteId Bottom) false {true} (λ _ → tt)
    .snd .snd .snd .snd .fst ≡ true
resumeSetsFlag = refl
