{-
  Even an identity layer can change what a composite implementation
  promises. Its interface may admit extra work, and we cannot in
  general discard that work while keeping both endpoints fixed.

  Take a flag that can be set but never cleared. Each identity layer
  can return immediately. Allow the intermediate transition to set the
  flag and a return may now have to report that change. If the only
  crossing point was the unset state, we may have lost it forever.

  This obstructs removal by a map of spans and can destroy full
  faithfulness of both concrete legs. See Appendix.SlackIdentity and
  Examples.SkewInterpretability for the ambiguity of the flag.
-}
module Towers.Examples.IdentityLayer where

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
open import Towers.Examples.Fixtures.Return using (Bottom; Label)
open import Towers.Straight.Base
open import Towers.Test
open import Cubical.Categories.Span.Comma using (restrictedCommaCompose)

open SpanMap
open import Towers.Appendix.SlackIdentity using (insertRight)
open import Towers.Appendix.ReturnCosts
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Unitors using (module UnitObstruction; module CrossingObstruction)
open import Towers.Straight.AsSkew using (fromStraight)
open import Towers.Straight.Return using (returnabilityId)

module FlagLayer where
  any idle : Test Bottom
  any _ = Unit
  idle {x} {y} _ = x ≡ y

  flags = idImpl Bottom
  layer = fromStraight flags
  module B = Stack layer layer any any
  module Both = SkewImplementation B.stack

  -- Set the flag while crossing from abstract false to concrete true.
  changed : Both.R.ob
  changed = true , false , (λ ()) , tt

open FlagLayer

-- Each constituent alone can return immediately without changing a bit.
idleLayer : Report.SpotTrip layer idle idle
-- Take the empty bridge run.
idleLayer x = x , Category.id Bottom , refl , refl

-- No return from changed can report an unchanged abstract bit.
-- Even the concrete budget is irrelevant.
compositeCannotStayIdle : Report.SpotTripAt B.stack idle any changed → ⊥
-- The lower run and observation advance both preserve true.
-- An idle abstract report would identify that result with false.
compositeCannotStayIdle ((l , u , d , _) , (((f , g) , _) , _) , p , _) =
  subst Label (sym p) (d (g tt))

private
  -- A layer that reports the entire input can return with no further work.
  copy : (P : Test Bottom) → Report.BoundedTrips layer P P idle
  copy P x {z} f pf = (z , f , Category.id Bottom , refl , refl) , pf

  -- Allow the incoming advance in the output budget. Either direction
  -- can then return without additional work on the side we just left.
  report : Report.BoundedTrips B.stack idle any idle
  report = reportCompose layer layer any any {idle} {idle} {idle} {any} {any}
    (λ _ _ _ _ → tt) (λ x {z} f p → (z , f , Category.id Bottom , tt , refl) , p)
    (copy idle)

  resume : Resume.BoundedTrips B.stack idle any idle
  resume = resumeCompose layer layer any any {idle} {idle} {idle} {any} {any}
    (λ _ _ _ _ → tt) (copy idle)
    (λ x {z} f p → (z , f , Category.id Bottom , tt , refl) , p)

-- Immediately switching back can account for the whole flag change.
bothReturnsAllowFlagChange :
  Report.SpotTrip B.stack any idle × Resume.SpotTrip B.stack any idle
-- Apply each guarantee to the empty request.
bothReturnsAllowFlagChange =
  Report.immediate B.stack {idle} {idle} {any} refl report ,
  Resume.immediate B.stack {idle} {idle} {any} refl resume

-- For skew stacking the obstruction survives even if both crossings
-- forbid slack. The flag can change on the way to a common future
-- elsewhere in the bridge. No choice of unit layer J repairs this.
module SkewUnits (J : SkewImplementation Bottom Bottom) where
  private
    module U = UnitObstruction Bottom (SkewImplementation.bridge J)
    exact = noSlack Bottom
    left = SkewImplementation.bridge (Stack.stack J layer exact exact)
    right = SkewImplementation.bridge (Stack.stack layer J exact exact)

  noLeftUnit : SpanMap flags left → SpanMap left flags → ⊥
  noLeftUnit put drop = true≢false
    (sym (U.leftUnitForcesEquality put drop {false} {true} (λ ())))

  noRightUnit : SpanMap flags right → SpanMap right flags → ⊥
  noRightUnit put drop = true≢false
    (sym (U.rightUnitForcesEquality put drop {false} {true} (λ ())))

-- Allow the flag to change at a realization point and even the
-- crossing alone cannot be mapped back to the identity.
noRealizationRemoval : SpanMap Both.realize flags → ⊥
noRealizationRemoval drop = true≢false (sym
  (CrossingObstruction.removeRealization Bottom any any drop {false} {true} (λ ()) tt))

-- A right unit J would have to reproduce the identity span. In
-- particular, some witness would end at true. Its incoming slack can
-- always be replaced by a transition from false, keeping that target.
noRightUnit : (J : Bridge Bottom Bottom) →
  SpanMap flags (restrictedCommaCompose flags J any) →
  SpanMap (restrictedCommaCompose flags J any) flags → ⊥
-- Apply put at true. Change only the input to false. Mapping that
-- pair back with drop would identify false with true.
noRightUnit J put drop =
  let w = put .map ⟅ true ⟆
      y = w .fst .fst .snd
      -- Keep y and reach its intermediate state from false.
      z : Bridge.B.ob (restrictedCommaCompose flags J any)
      z = (((false , y) , (λ ())) , tt)
      e = (λ i → put .leg₂ (~ i) ⟅ true ⟆) ∙
          (λ i → drop .leg₂ (~ i) ⟅ z ⟆) ∙
          (λ i → drop .leg₁ i ⟅ z ⟆)
  in subst Label e tt

-- Specialize noRightUnit to the identity layer. Insertion is
-- available, so a map back would give the forbidden pair of maps.
noRemoval : SpanMap (restrictedCommaCompose flags flags any) flags → ⊥
-- Use insertRight for the map into the composite.
noRemoval = noRightUnit flags (insertRight flags any tt)

-- With just one represented intermediate state, even an unlimited output budget
-- cannot fix the problem. The intermediate slack leaves that point forever.
private
  -- Every abstract flag is represented by the clear intermediate flag.
  fixed : Bridge Bottom Bottom
  fixed = S.span Bottom (𝟙⟨ Bottom ⟩) (Constant Bottom Bottom false)

  module F = Stack (fromStraight fixed) layer any any

  -- The intermediate advance sets the flag beyond the upper image.
  escaped : SkewImplementation.R.ob F.stack
  escaped = true , false , (λ ()) , tt

-- Before stacking, we can return immediately.
fixedReturns : Report.SpotTrip (fromStraight fixed) any any
-- Take the empty bridge run at each flag.
fixedReturns x = x , Category.id Bottom , tt , tt

-- After stacking, even unlimited slack cannot get back to false.
noReturnAfterEscape : Report.SpotTripAt F.stack any any escaped → ⊥
-- The lower run d and the observation advance u would have to clear the bit.
noReturnAfterEscape ((v , o , u , _) , (((_ , d) , _) , _) , _) = u (d tt)
