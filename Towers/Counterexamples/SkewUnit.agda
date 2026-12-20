{-
  Even an identity layer can change what a composite implementation
  promises. Its interface may admit extra work, and we cannot in
  general discard that work while keeping both endpoints fixed.

  Take a flag that can be set but never cleared. Each identity layer
  can return immediately. Allow the middle transition to set the
  flag and a return may now have to report that change. If the only
  safe point was the unset state, we may have lost it forever.

  This obstructs removal by a map of spans and can destroy soundness
  of each direction. Yet once we fix the witnesses, including their
  lags, every concrete transition still has a unique abstract meaning.
  Compare Skew.Unitors and Skew.EffectMeaning.
-}
module Towers.Counterexamples.SkewUnit where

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
open import Towers.Skew.Discrepancy
open import Towers.Skew.Forward
open import Towers.Skew.Switch
open import Towers.Skew.Laws

open SpanMap
open SkewImplementation

private
  any idle : Test Bottom
  any _ = Unit
  idle {x} {y} _ = x ≡ y

  flags = idImpl Bottom
  layer = aligned flags
  effects = alignedEffects flags
  module B = Budgeted layer layer any any

  -- Start at abstract false and realize concrete true. The middle
  -- transition sets the flag before any further work is requested.
  changed : View.O.ob (realize B.composite)
  changed = (((false , true) , (λ ())) , tt)

-- Each layer alone meets the idle budget. The composite must allow
-- the flag change already present in the realization witness.
idleLayer : ∀ r → BoundedReturn layer effects idle idle r
idleLayer = alignedReturn flags idle idle refl refl

-- An idle abstract report would have to leave false unchanged.
-- The observation starts with a flag already set.
idleFails : BoundedReturn B.composite
  (compositeEffects layer layer any any effects effects) idle idle changed → ⊥
idleFails ((((v , o) , u) , _) , d , _ , _ , p , _) =
  subst Label (sym p) (u (d tt))

-- Allow the incoming lag in the output budget and the same two
-- layers work for every realization witness.
private
  outer middle : SwitchBudget Bottom
  outer = budget idle any idle
  middle = budget any idle any

  both : TwoWay B.composite
    (compositeEffects layer layer any any effects effects)
    (compositeEffects layer layer any any effects effects) outer outer
  both = twoWayCompose layer layer effects effects effects effects
    outer middle middle outer (λ _ _ _ _ → tt) (λ _ _ _ _ → tt)
    (switchId Bottom any any tt , switchId Bottom idle idle refl)
    (switchId Bottom idle idle refl , switchId Bottom any any tt)

allowChange :
  (∀ r → BoundedReturn B.composite
    (compositeEffects layer layer any any effects effects) any idle r) ×
  (∀ o → BoundedReturn (reverseSkew B.composite)
    (compositeEffects layer layer any any effects effects) any idle o)
allowChange =
  bothReturns B.composite
    (compositeEffects layer layer any any effects effects)
    (compositeEffects layer layer any any effects effects)
    outer outer refl refl both

-- A right unit J would have to reproduce the identity span. In
-- particular, some witness would end at true. Its incoming lag can
-- always be replaced by a transition from false, keeping that target.
noRightUnit : (J : Implementation Bottom Bottom) →
  SpanMap flags (restrictedCommaCompose flags J any) →
  SpanMap (restrictedCommaCompose flags J any) flags → ⊥
noRightUnit J put drop =
  let w = put .map ⟅ true ⟆
      y = w .fst .fst .snd
      z : View.O.ob (restrictedCommaCompose flags J any)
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
-- cannot fix the problem. The middle lag leaves that point forever.
private
  fixed : Implementation Bottom Bottom
  fixed = S.span Bottom (𝟙⟨ Bottom ⟩) (Constant Bottom Bottom false)

  module F = Budgeted (aligned fixed) layer any any

  escaped : View.O.ob (realize F.composite)
  escaped = (((false , true) , (λ ())) , tt)

fixedReturns : ∀ r →
  BoundedReturn (aligned fixed) (alignedEffects fixed) any any r
fixedReturns = alignedReturn fixed any any tt tt

noReturnAfterEscape : (rel : TransitionCorrespondence F.composite) →
  BoundedReturn F.composite rel any any escaped → ⊥
noReturnAfterEscape rel ((((v , o) , u) , _) , d , _) = u (d tt)

open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Foundations.Equiv using (idEquiv)
open import Towers.Skew.Transposition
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
  module R = View (realize B.composite)
  unset : R.O.ob
  unset = (((false , false) , (λ x → x)) , tt)

-- Even a concrete identity needs an abstract explanation. Starting
-- at true and ending at an unchanged false would reverse the flag.
noIdleAdjunction : {S : Test Bottom} {T : Functor R.O R.O}
  {δ : NatTrans (𝟙⟨ R.O ⟩) T} →
  AdjunctionUpToSimple B.composite idle S T δ → ⊥
noIdleAdjunction e =
  subst Label (sym (abstractSimple e unset))
    (interpretTransition e changed unset (λ x → x) tt)
  where open AdjunctionUpToSimple

open import Towers.Skew.Soundness
open import Towers.Soundness using (isSound; sound→injective)

-- Two sound layers. The same concrete true can realize false or true,
-- depending on the lag. Dually, false can report either flag.
flagsSound : isSkewSound layer
flagsSound = skewSoundId Bottom

private
  setFlag : R.O.ob
  setFlag = (((true , true) , (λ x → x)) , tt)

realizationAmbiguous : isSound (realize B.composite) → ⊥
realizationAmbiguous sound = true≢false
  (sound→injective (realize B.composite) sound setFlag changed refl)

observationAmbiguous : isSound (S.converseSpan (observe B.composite)) → ⊥
observationAmbiguous sound = true≢false
  (sound→injective (S.converseSpan (observe B.composite))
    sound changed unset refl)

open import Towers.Skew.EffectMeaning

-- Fix the witnesses, including their lags. Every concrete transition now
-- has exactly one abstract meaning despite both ambiguities above.
flagMeaning : isEffectMeaningUnique B.composite
  (compositeEffects layer layer any any effects effects)
flagMeaning = uniqueMeaningCompose layer layer any any effects effects
  (alignedMeaning flags (flagsSound .fst .snd))
  (alignedMeaning flags (flagsSound .fst .snd))
