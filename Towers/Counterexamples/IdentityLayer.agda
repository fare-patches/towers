{-
  Even an identity layer can change what a composite implementation
  promises. Its interface may admit extra work, and we cannot in
  general discard that work while keeping both endpoints fixed.

  Take a flag that can be set but never cleared. Each identity layer
  can return immediately. Allow the middle transition to set the
  flag and a return may now have to report that change. If the only
  safe point was the unset state, we may have lost it forever.

  This obstructs removal by a map of spans and can destroy full
  faithfulness of both concrete legs. See Skew.Slack.Properties and
  Counterexamples.SkewInterpretability for the ambiguity of the flag.
-}
module Towers.Counterexamples.IdentityLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (false; true; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant using (Constant)
import Cubical.Categories.Span.Base as S
open import Cubical.Categories.Span.Map using (SpanMap)
open import Towers.Counterexamples.Fixtures.Return using (Bottom; Label)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Budget
open import Towers.Skew.BoundedSpotTrips
open import Towers.Skew.Trips
open import Towers.Skew.BoundedTrips
open import Towers.Skew.Slack.Properties using (insertRight)

open SpanMap
open SkewImplementation

private
  any idle : Test Bottom
  any _ = Unit
  idle {x} {y} _ = x ≡ y

  flags = idImpl Bottom
  layer = aligned flags
  rel = alignedCorrespondence flags
  module B = Budgeted layer layer any any
  -- The two identity layers use the same relation in either direction.
  flagCorrespondence = compositeCorrespondence layer layer any any rel rel

  -- Start at abstract false and realize concrete true. The middle
  -- transition sets the flag before any further work is requested.
  changed : DirectionalSkewView.R.ob B.composite
  changed = (((false , true) , (λ ())) , tt)

-- Each layer alone meets the idle budget. The composite must allow
-- the flag change already present in the realization witness.
idleLayer : BoundedSpotTrip layer rel idle idle
idleLayer = alignedBoundedSpotTrip flags idle idle refl refl

-- An idle abstract report would have to leave false unchanged.
-- The observation starts with a flag already set.
compositeCannotStayIdle : BoundedSpotTripAt B.composite flagCorrespondence idle idle changed → ⊥
compositeCannotStayIdle ((((v , o) , u) , _) , d , _ , _ , p , _) =
  subst Label (sym p) (u (d tt))

open import Towers.Skew.Slack using (identitySlack)
open import Towers.Skew.Slack.Implementation using (withSlack; correspondenceWithSlack)

-- Add no new slack to either crossing. Can we now promise that an
-- immediate return reports only the new departure slack, as we can
-- for aligned inputs? No. The original departure changed the flag.
-- Every return still sees true.
private
  enriched = withSlack B.composite idle idle
  stillChanged : SkewView.Going.ob enriched
  stillChanged = (((false , changed) , Category.id Bottom) , refl)

slackCannotStayIdle : BoundedSpotTripAt enriched
  (correspondenceWithSlack B.composite idle idle flagCorrespondence)
  idle (identitySlack Bottom) stillChanged → ⊥
slackCannotStayIdle ((((_ , (((v , o) , u) , _)) , k) , _) , d , _ , _ , p , _) =
  subst Label (sym p) (u (k (d tt)))

-- Allow the incoming slack in the output budget and the same two
-- layers work for every realization witness.
private
  outer middle : TripBudget Bottom
  outer = budget idle any idle
  middle = budget any idle any

  innerTrip = boundedReturnabilityId Bottom any any tt
  outerTrip = boundedReturnabilityId Bottom idle idle refl

  both : BoundedTrips B.composite flagCorrespondence flagCorrespondence outer outer
  both = boundedTripsCompose layer layer rel rel rel rel
    outer middle middle outer (λ _ _ _ _ → tt) (λ _ _ _ _ → tt)
    (innerTrip , outerTrip) (outerTrip , innerTrip)

bothReturnsAllowFlagChange :
  BoundedSpotTrips B.composite flagCorrespondence flagCorrespondence any idle any idle
bothReturnsAllowFlagChange =
  trips→spotTrips B.composite flagCorrespondence flagCorrespondence
  outer outer refl refl both

-- A right unit J would have to reproduce the identity span. In
-- particular, some witness would end at true. Its incoming slack can
-- always be replaced by a transition from false, keeping that target.
noRightUnit : (J : Implementation Bottom Bottom) →
  SpanMap flags (restrictedCommaCompose flags J any) →
  SpanMap (restrictedCommaCompose flags J any) flags → ⊥
noRightUnit J put drop =
  let w = put .map ⟅ true ⟆
      y = w .fst .fst .snd
      z : DirectionalView.W.ob (restrictedCommaCompose flags J any)
      z = (((false , y) , (λ ())) , tt)
      e = (λ i → put .leg₂ (~ i) ⟅ true ⟆) ∙
          (λ i → drop .leg₂ (~ i) ⟅ z ⟆) ∙
          (λ i → drop .leg₁ i ⟅ z ⟆)
  in subst Label e tt

-- Specialize noRightUnit to the identity layer. Insertion is
-- available, so a map back would give the forbidden pair of maps.
noRemoval : SpanMap (restrictedCommaCompose flags flags any) flags → ⊥
noRemoval = noRightUnit flags (insertRight flags any tt)

-- With just one upper safe point, even an unlimited output budget
-- cannot fix the problem. The middle slack leaves that point forever.
private
  fixed : Implementation Bottom Bottom
  fixed = S.span Bottom (𝟙⟨ Bottom ⟩) (Constant Bottom Bottom false)

  module F = Budgeted (aligned fixed) layer any any

  escaped : DirectionalSkewView.R.ob F.composite
  escaped = (((false , true) , (λ ())) , tt)

fixedReturns : BoundedSpotTrip (aligned fixed) (alignedCorrespondence fixed) any any
fixedReturns = alignedBoundedSpotTrip fixed any any tt tt

noReturnAfterEscape : (rel : TransitionCorrespondence F.composite) →
  BoundedSpotTripAt F.composite rel any any escaped → ⊥
noReturnAfterEscape rel ((((v , o) , u) , _) , d , _) = u (d tt)

open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Foundations.Equiv using (idEquiv)
open import Towers.Skew.RoundtripRecovery
open import Towers.Skew.AlignedAdjunction

-- Each identity layer translates exactly. In the composite we may
-- observe true from false, yet choose false as the destination.
-- Interpreting the concrete identity would have to clear the flag
-- unless the abstract advance itself is allowed to set it.
flagAdjunction : AdjunctionUpToSimple layer idle idle
  (𝟙⟨ Bottom ⟩) (idTrans (𝟙⟨ Bottom ⟩))
flagAdjunction = alignedAdjunction flags (λ _ _ → idEquiv _ .snd)
  (𝟙⟨ Bottom ⟩) (idTrans (𝟙⟨ Bottom ⟩)) (λ _ _ → idEquiv _ .snd)
  idle idle (λ _ → refl) (λ _ → refl)

private
  open DirectionalSkewView B.composite using (R)
  unset : R.ob
  unset = (((false , false) , (λ x → x)) , tt)

-- Even a concrete identity needs an abstract explanation. Starting
-- at true and ending at an unchanged false would reverse the flag.
noIdleAdjunction : {S : Test Bottom} {T : Functor R R}
  {δ : NatTrans (𝟙⟨ R ⟩) T} →
  AdjunctionUpToSimple B.composite idle S T δ → ⊥
noIdleAdjunction e =
  subst Label (sym (abstractSimple e unset))
    (interpretTransition e changed unset (λ x → x) tt)
  where open AdjunctionUpToSimple
