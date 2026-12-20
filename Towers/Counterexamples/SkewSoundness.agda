{-
  A spot inspection can require no further machine work even when
  the current machine state has two different source meanings.

  Stack two copies of the identity implementation of a flag that
  can be set but never cleared. Allow the interface to set the flag.
  Observing false can report false now or true after the lag.
  Realizing false or true can leave the same machine flag set.

  Each spot trip knows the incoming lag. It can report that change
  and leave the visited computation untouched. Soundness asks more.
  It must be possible to read the concrete state unambiguously
  without being told which lag was chosen.
-}
module Towers.Counterexamples.SkewSoundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Category
import Cubical.Categories.Span.Base as S
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget
open import Towers.Skew.Trip
open import Towers.Skew.SpotTrip
open SkewImplementation

private
  any : Test Bottom
  any _ = Unit
  flags = idImpl Bottom
  layer = aligned flags
  effects = alignedEffects flags
  module B = Budgeted layer layer any any
  flagEffects = compositeEffects layer layer any any effects effects

  open SkewView B.composite using (R)
  -- The same triples serve in both directions. The first state
  -- is the input and the second is the output.
  unset changed : R.ob
  unset = (((false , false) , (λ x → x)) , tt)
  changed = (((false , true) , (λ ())) , tt)

import Towers.Skew.Soundness as Skew
import Towers.Soundness as Implementation

-- Two sound layers. The same concrete true can realize false or true,
-- depending on the lag. Dually, false can report either flag.
flagsSound : Skew.isSound layer
flagsSound = Skew.soundId Bottom

private
  setFlag : R.ob
  setFlag = (((true , true) , (λ x → x)) , tt)

realizationAmbiguous : Implementation.isSound (realize B.composite) → ⊥
realizationAmbiguous sound = true≢false
  (Implementation.sound→injective (realize B.composite) sound setFlag changed refl)

observationAmbiguous : Implementation.isSound (S.converseSpan (observe B.composite)) → ⊥
observationAmbiguous sound = true≢false
  (Implementation.sound→injective (S.converseSpan (observe B.composite))
    sound changed unset refl)

-- Nor can we repair soundness just by allowing ambiguous states.
-- At concrete true, a change from setFlag to changed would have
-- to clear the abstract flag. At concrete false, a change from
-- changed to unset would do the same. Neither concrete identity lifts.
noRealizationLift : SkewView.R B.composite [ setFlag , changed ] → ⊥
noRealizationLift ((f , _) , _) = f tt

noObservationLift : SkewView.O B.composite [ changed , unset ] → ⊥
noObservationLift ((_ , f) , _) = f tt

import Towers.Skew.Soundness.Composition as Interface

-- Both layers are sound. It is the interface that fails the test.
unsoundInterface : Interface.isSoundInterface layer layer any any → ⊥
unsoundInterface ok =
  realizationAmbiguous (Interface.soundCompose layer layer any any flagsSound ok .fst)

open import Towers.Skew.UniqueExplanation

-- Fix the witnesses, including their lags. Every concrete transition now
-- has exactly one abstract meaning despite both ambiguities above.
fixedEndpointsExplainUniquely : hasUniqueExplanation B.composite
  flagEffects
fixedEndpointsExplainUniquely =
  uniqueExplanationCompose layer layer any any effects effects
  (alignedExplanationUnique flags (flagsSound .fst .snd))
  (alignedExplanationUnique flags (flagsSound .fst .snd))

-- Return at y with no further lag. The work at home is exactly
-- the incoming lag d, which may have set the flag.
readBack : StrongSpotTrip B.composite flagEffects any
readBack (((x , y) , d) , _) =
  (((y , y) , id) , tt) , id , (refl , refl) , d , tt ,
  id , (id , refl , refl) , (d , refl , refl)
  where id = Category.id Bottom {y}

resume : StrongSpotTrip (reverseSkew B.composite) flagEffects any
resume = readBack

-- The same composite becomes unambiguous in both directions if we
-- keep the lower witness and its lag. From false, staying at false
-- and setting the flag are now two distinct inputs to the debugger.
open import Towers.Skew.Soundness.WithLag

soundWithFlagLag :
  Implementation.isSound (realizationWithLag layer layer any any) ×
  Implementation.isSound (observationWithLag layer layer any any)
soundWithFlagLag = soundWithLag layer layer any any flagsSound
