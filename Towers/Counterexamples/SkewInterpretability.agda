{-
  A spot inspection can require no further machine work even when
  the current machine state has two different source meanings.

  Stack two copies of the identity implementation of a flag that
  can be set but never cleared. Allow the interface to set the flag.
  Observing false can report false now or true after the slack.
  Realizing false or true can leave the same machine flag set.

  Fix the realization and observation, including both slack transitions, and
  every intervening transition has a unique interpretation. Neither
  concrete leg even lifts all identities between its own witnesses.
  Thus interpretability requires neither leg to be a full embedding.
-}
module Towers.Counterexamples.SkewInterpretability where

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
open import Towers.Skew.Pair
open import Towers.Skew.Composition
open import Towers.Skew.Trips
open import Towers.Skew.SpotTrip
open JourneyPair

private
  any : Test Bottom
  any _ = Unit
  flags = idImpl Bottom
  layer = aligned flags
  rel = alignedCorrespondence flags
  module B = Budgeted layer layer any any
  flagCorrespondence = compositeCorrespondence layer layer any any rel rel

  open DirectionalSkewView B.composite using (R; O)
  -- The same triples serve in both directions. The first state
  -- is the input and the second is the output.
  unset changed : R.ob
  unset = (((false , false) , (λ x → x)) , tt)
  changed = (((false , true) , (λ ())) , tt)

open import Towers.Skew.Interpretability.ForPair
open import Towers.Skew.Interpretability.Composition
open import Towers.Skew.Interpretability.Aligned
import Towers.Skew.Interpretability.Strong as E
open import Towers.Skew.Slack using (identitySlack)
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
import Towers.Interpretability as Ordinary

-- Two identity layers. The same concrete true can realize false or true,
-- depending on the slack. Dually, false can report either flag.
flagsEmbedded : E.BothLegsFullEmbeddings layer
flagsEmbedded = E.embeddingsId Bottom

private
  setFlag : R.ob
  setFlag = (((true , true) , (λ x → x)) , tt)

open import Cubical.Categories.Span.Relation using (LeftUnique)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Categories.Functor.Base using (Functor)

realizationAmbiguous : LeftUnique (realize B.composite) → ⊥
realizationAmbiguous agree = true≢false (agree setFlag changed refl)

observationAmbiguous : LeftUnique (S.converseSpan (observe B.composite)) → ⊥
observationAmbiguous agree = true≢false (agree changed unset refl)

-- Identity slack gives strong interpretability. Composing with
-- unrestricted slack changes the policy. No choice of correspondence
-- or outer tests can recover the lost starting witness.
strongLayer : E.StrongInterpretability layer rel (identitySlack Bottom) (identitySlack Bottom)
strongLayer = E.strongInterpretabilityId Bottom

notStrong : (corr : TransitionCorrespondence B.composite) →
  ∀ {up down : Test Bottom} → E.StrongInterpretability B.composite corr up down → ⊥
notStrong corr (((r , _) , _) , _) =
  realizationAmbiguous (λ x y p → cong R.abstractState (isEmbedding→Inj r x y p))

-- The failure goes beyond ambiguity of states.
-- At concrete true, a change from setFlag to changed would have
-- to clear the abstract flag. At concrete false, a change from
-- changed to unset would do the same. Neither concrete identity lifts.
noRealizationLift : DirectionalSkewView.R B.composite [ setFlag , changed ] → ⊥
noRealizationLift ((f , _) , _) = f tt

noObservationLift : DirectionalSkewView.O B.composite [ changed , unset ] → ⊥
noObservationLift ((_ , f) , _) = f tt

realizationNotFullyFaithful : Functor.isFullyFaithful R.concreteLeg → ⊥
realizationNotFullyFaithful ff = noRealizationLift (invEq (_ , ff setFlag changed) (Category.id Bottom {true}))

observationNotFullyFaithful : Functor.isFullyFaithful O.concreteLeg → ⊥
observationNotFullyFaithful ff = noObservationLift (invEq (_ , ff changed unset) (Category.id Bottom {false}))

import Towers.Skew.Interpretability.StrongComposition as Interface

-- Both layers have full embeddings. Their composite loses both.
interfaceFails : Interface.InterfaceEmbeddings layer layer any any → ⊥
interfaceFails ok =
  realizationNotFullyFaithful (Interface.embeddingsCompose layer layer any any flagsEmbedded ok .fst .snd)

-- Each identity layer even determines the endpoint witnesses.
-- The stack loses that property but retains faithful interpretability.
-- Fix the witnesses, including the slack, and even the evidence is unique.
faithfulLayer : Ordinary.FaithfulInterpretability flags
faithfulLayer = Ordinary.faithfulInterpretabilityId {A = Bottom}

compositeInterpretable : Interpretability B.composite flagCorrespondence
compositeInterpretable = interpretabilityCompose layer layer any any rel rel
  (interpretabilityId Bottom) (interpretabilityId Bottom)

compositeFaithful : FaithfulInterpretability B.composite flagCorrespondence
compositeFaithful = faithfulInterpretabilityCompose layer layer any any rel rel
  (faithfulInterpretabilityId Bottom) (faithfulInterpretabilityId Bottom)

-- Return at y with no further slack. The work at home is exactly
-- the incoming slack d, which may have set the flag.
readBack : StrongSpotTrip B.composite flagCorrespondence any
readBack (((x , y) , d) , _) =
  (((y , y) , id) , tt) , id , (refl , refl) , d , tt ,
  id , (id , refl , refl) , (d , refl , refl)
  where id = Category.id Bottom {y}

resume : StrongSpotTrip (reverseSkew B.composite) flagCorrespondence any
resume = readBack

-- The same composite becomes unambiguous in both directions if we
-- keep the lower witness and its slack. From false, staying at false
-- and setting the flag are now two distinct inputs to the debugger.
open import Towers.Skew.Interpretability.WithSlack

embeddingsWithFlagSlack :
  Ordinary.StrongInterpretability (realizationWithSlack layer layer any any) ×
  Ordinary.StrongInterpretability (observationWithSlack layer layer any any)
embeddingsWithFlagSlack = strongWithSlack layer layer any any flagsEmbedded
