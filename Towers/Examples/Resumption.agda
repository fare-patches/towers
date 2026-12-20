{-
  Resuming at the meaning we just observed can require concrete
  work. The first example shows how. The second shows why taking
  an abstract step before choosing a representation is different.

  A machine can set an initialization flag but cannot clear it.
  The debugger accepts either value, while the loader always sets
  the flag. If the abstract computation ignores the flag, we can
  resume by setting it without changing the abstract state.

  Now make the flag visible at both levels. Setting it before we
  choose a representation means that an immediate observation
  already reports true. To start at false, resume there first and
  ask for the transition to true afterwards.

  Finally, a one-state computation can emit an event. Every
  transition preserves the state, but only one does nothing.
-}
module Towers.Examples.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; true; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Skew.Base
open import Towers.Skew.Trip
open import Towers.Skew.BoundedRoundtrips
open import Towers.Implementation
open import Towers.Realizability.Properties using (weaklyRealizableId)
open import Towers.Observation.Properties using (observableId)
open import Towers.Test using (Test)
open import Towers.Skew.Roundtrip
open import Towers.Skew.Excursion using (module Excursion; ExcursionThroughAbstract; ExcursionThroughConcrete)
open import Towers.Skew.Totality
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.Fixtures.Effects using (Silent; Effects)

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
  initialize .Excursion.takeHome _ _ _ _ = tt
  initialize .Excursion.before _ _ _ = refl
  initialize .Excursion.after _ _ _ = refl

-- Use the identity at c as the observation prefix, even when c
-- has not been initialized.
observeNow : TotalObservation flag (λ _ → Unit)
observeNow c = c , (λ x → x) , tt , c , refl

-- There is only one abstract state to represent. initialize takes
-- us to its chosen representation from either observation.
resume : StrongRoundtrip (reverseSkew flag) (realizedEffects flag initialize) (λ _ → Unit)
resume = strongRoundtripFromExcursion flag initialize (λ _ → Unit)
  (λ _ → tt , refl) (λ _ _ _ → tt)

-- In the other direction we start with the flag already set. Reading
-- it back requires no machine step. Both proofs use the same theorem.
private
  readFlag : ExcursionThroughConcrete flag
  readFlag .Excursion.takeHome _ _ _ = tt
  readFlag .Excursion.before _ _ _ = refl
  readFlag .Excursion.after _ _ _ = refl

readBack : StrongRoundtrip flag (observedEffects flag readFlag) (λ _ → Unit)
readBack = strongRoundtripFromExcursion (reverseSkew flag) readFlag (λ _ → Unit)
  (λ c → c , refl) (λ _ _ _ → tt)

-- An irreversible abstract prefix. The realization sets the flag
-- before reporting it. There is no suffix back to false.
private
  flags = idImpl Bottom
  anyStep : Test Bottom
  anyStep _ = Unit

  setFlag : DirectPrefix flags anyStep false
  setFlag = true , (λ _ → tt) , tt

  report = observability→trip flags {anyStep}
    (observableId Bottom anyStep tt)
  check = roundtripFromEffectBound (aligned flags) {alignedEffects flags} {anyStep}
    {anyStep} report (λ _ _ _ _ _ _ → tt)

reportsSetFlag : SkewView.O.abstractState (aligned flags)
  (check (setFlag .fst) .fst) ≡ true
reportsSetFlag = refl

-- Resume at false and take the irreversible step to true.
resumeSetsFlag :
  let resumeHere = sameStateFromStrong (reverseSkew (aligned flags))
        {alignedEffects (S.converseSpan flags)} {anyStep}
        (alignedStrongRoundtrip (S.converseSpan flags) anyStep tt)
      _ , _ , _ , _ , destination , _ =
        roundtripThenWeakLift (reverseSkew (aligned flags)) {anyStep} resumeHere
          (weaklyRealizableId Bottom) false {true} (λ _ → tt)
  in destination ≡ true
resumeSetsFlag = refl

-- Suppose resuming must emit a notification. In Effects, false
-- denotes the event and true the identity. Both end at tt.
private
  notifications = idImpl Effects
  layer = aligned notifications
  match = alignedEffects (S.converseSpan notifications)

  notify : Test Effects
  notify f = f ≡ false

-- The state is unchanged. An ordinary return can faithfully report
-- the notification if both budgets permit it.
notifyAtSameState : SameStateRoundtrip (reverseSkew layer) notify
notifyAtSameState o = o , refl , false , refl

notifyOnReturn : BoundedRoundtrip (reverseSkew layer) match notify notify
notifyOnReturn o = o , false , refl , false , refl , false , refl , refl

-- To resume strongly the same witness transition g would have to
-- be both the abstract identity and the concrete notification.
noSilentNotification : StrongRoundtrip (reverseSkew layer) match notify → ⊥
noSilentNotification resume with resume tt
... | r , h , (p , q) , d , emitted , g , abstractEq , concreteEq =
  true≢false (sym q ∙ sym abstractEq ∙ concreteEq ∙ emitted)
