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
  Treating every bridge state as a safe point would therefore lose
  even WeakInterpretability.
-}
module Towers.Examples.SkewInterpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
import Cubical.Categories.Span.Base as S
open import Towers.Examples.Fixtures.Return using (Bottom)
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Interpretability
open import Towers.Straight.AsSkew using (fromStraight; strongInterpretabilityId; uniqueImmediateObservation→embedding)
open import Towers.Experiments.Independent.SpotTrip
open import Towers.Experiments.Independent.Pair using (module FromBridge; reverseSkew)
open FromBridge
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
import Towers.Straight.Interpretability as Straight

private
  any : Test Bottom
  any _ = Unit
  flags = idImpl Bottom
  layer = fromStraight flags
  composite = Stack.stack layer layer any any
  open SkewImplementation composite using (R; O)

  -- The lower point comes first in both cases. Slack runs from
  -- source to machine on resumption and from machine to source on inspection.
  setFlag changedR : R.ob
  setFlag = true , true , (λ x → x) , tt
  changedR = true , false , (λ ()) , tt

  unset changedO : O.ob
  unset = false , false , (λ x → x) , tt
  changedO = false , true , (λ ()) , tt

open import Cubical.Categories.Span.Relation using (LeftUnique)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Categories.Functor.Base using (Functor)

realizationAmbiguous : LeftUnique (realize composite) → ⊥
realizationAmbiguous agree = true≢false (agree setFlag changedR refl)

observationAmbiguous : LeftUnique (S.converseSpan (observe composite)) → ⊥
observationAmbiguous agree = true≢false (agree changedO unset refl)

strongLayer : StrongInterpretability layer (noSlack Bottom)
strongLayer = strongInterpretabilityId Bottom

-- Keep both ways of resuming at true. If we always observe immediately,
-- remembering which way we resumed suffices for strong interpretation.
module ImmediateObservation where
  stack = Stack.stack layer layer (noSlack Bottom) any

  ambiguousStart : LeftUnique (realize stack) → ⊥
  ambiguousStart agree = true≢false (agree setFlag changedR refl)

  strong : StrongInterpretability stack (noSlack Bottom)
  strong = stackStrongInterpretability layer layer (noSlack Bottom) any
    (noSlack Bottom) strongLayer strongLayer

-- If we observe the machine immediately, both reports of false are admissible.
notStrong : StrongInterpretability composite (noSlack Bottom) → ⊥
notStrong (unique , _) =
  observationAmbiguous (λ x y p → cong O.abstractState (isEmbedding→Inj (uniqueImmediateObservation→embedding composite unique) x y p))

-- The failure goes beyond ambiguity of states.
-- At concrete true, a change from setFlag to changedR would have
-- to clear the abstract flag. At concrete false, a change from
-- changedO to unset would do the same. Neither concrete identity lifts.
noRealizationLift : SkewImplementation.R composite [ setFlag , changedR ] → ⊥
noRealizationLift (((f , _) , _) , _) = f tt

noObservationLift : SkewImplementation.O composite [ changedO , unset ] → ⊥
noObservationLift (((f , _) , _) , _) = f tt

realizationNotFullyFaithful : Functor.isFullyFaithful R.concreteLeg → ⊥
realizationNotFullyFaithful ff = noRealizationLift (invEq (_ , ff setFlag changedR) (Category.id Bottom {true}))

observationNotFullyFaithful : Functor.isFullyFaithful O.concreteLeg → ⊥
observationNotFullyFaithful ff = noObservationLift (invEq (_ , ff changedO unset) (Category.id Bottom {false}))

-- A straight interpretation would also have to explain doing nothing
-- between two realization points over true. Going from setFlag to
-- changedR would clear the source flag, which the program cannot do.
bridgeNotWeaklyInterpretable :
  Straight.WeakInterpretability (SkewImplementation.bridgeSpan composite) → ⊥
bridgeNotWeaklyInterpretable liftRun =
  PT.rec isProp⊥ (λ w → noRealizationLift (fst w))
    (liftRun (SkewImplementation.realizeAt composite setFlag)
             (SkewImplementation.realizeAt composite changedR)
             (Category.id Bottom {true}))

-- From a realization point to an observation point the lift is unique.
compositeFaithful : FaithfulInterpretability composite
compositeFaithful = stackFaithfulInterpretability layer layer any any
  (strongLayer .snd) (strongLayer .snd)

compositeInterpretable : Interpretability composite
compositeInterpretable = faithful→ordinary composite compositeFaithful

-- Returning immediately accounts for the incoming slack d.
readBack : StrongSpotTrip (crossings composite) (correspondence composite) any
readBack (y , x , d , _) =
  (y , y , id , tt) , id , (refl , refl) , d , tt , (((d , id) , id) , refl) , refl , refl
  where id = Category.id Bottom {y}

resume : StrongSpotTrip (reverseSkew (crossings composite)) (reverseCorrespondence composite) any
resume (y , x , d , _) =
  (x , x , id , tt) , id , (refl , refl) , d , tt , (((id , d) , id) , refl) , refl , refl
  where id = Category.id Bottom {x}

-- The same composite becomes unambiguous in both directions if we
-- keep the lower witness and its slack. From false, staying at false
-- and setting the flag are now two distinct requests.
open import Towers.Experiments.Independent.WithSlack using (realizationWithSlack; observationWithSlack; strongWithSlack)

embeddingsWithFlagSlack :
  Straight.StrongInterpretability (realizationWithSlack (crossings layer) (crossings layer) any any) ×
  Straight.StrongInterpretability (observationWithSlack (crossings layer) (crossings layer) any any)
embeddingsWithFlagSlack = strongWithSlack (crossings layer) (crossings layer) any any (Straight.strongInterpretabilityId {A = Bottom} , Straight.strongInterpretabilityId {A = Bottom})
