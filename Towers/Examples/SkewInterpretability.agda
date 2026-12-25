{-
  The same concrete state can have two abstract meanings even
  when observing it requires no further concrete work.

  Stack two copies of the identity implementation of a flag that
  can be set but never cleared. Allow the interface to set the flag.
  Observing false can report false now or true after the slack.
  Realizing false or true can leave the same concrete flag set.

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
open import Towers.Appendix.ReturnCosts
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
import Towers.Straight.Interpretability as Straight

private
  -- Permit the flag change as intermediate slack in either direction.
  any : Test Bottom
  any _ = Unit
  flags = idImpl Bottom
  layer = fromStraight flags
  composite = Stack.stack layer layer any any
  open SkewImplementation composite using (R; O)

  -- The lower point comes first in both cases. Slack runs from
  -- abstract to concrete on resumption and the other way on inspection.
  setFlag changedR : R.ob
  setFlag = true , true , (λ x → x) , tt
  changedR = true , false , (λ ()) , tt

  unset changedO : O.ob
  unset = false , false , (λ x → x) , tt
  changedO = false , true , (λ ()) , tt

open import Cubical.Categories.Span.Relation using (LeftUnique)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Categories.Functor.Base using (Functor)

-- The set concrete bit can result from either abstract starting value.
realizationAmbiguous : LeftUnique (realize composite) → ⊥
-- Compare setting the bit in transit with starting at true.
realizationAmbiguous agree = true≢false (agree setFlag changedR refl)

-- The clear concrete bit also admits two reports.
observationAmbiguous : LeftUnique (S.converseSpan (observe composite)) → ⊥
-- Compare reading immediately with first finishing the store.
observationAmbiguous agree = true≢false (agree changedO unset refl)

-- Each constituent layer alone is strong with no slack.
strongLayer : StrongInterpretability layer (noSlack Bottom)
-- Apply the identity theorem to the flag.
strongLayer = strongInterpretabilityId Bottom

-- Keep both ways of resuming at true. If we always observe immediately,
-- remembering which way we resumed suffices for strong interpretation.
module ImmediateObservation where
  stack = Stack.stack layer layer (noSlack Bottom) any

  -- Immediate observation still leaves the initial pairing ambiguous.
  ambiguousStart : LeftUnique (realize stack) → ⊥
  -- The two earlier realization points remain admissible.
  ambiguousStart agree = true≢false (agree setFlag changedR refl)

  -- Remembering the departure suffices for strong interpretation here.
  strong : StrongInterpretability stack (noSlack Bottom)
  -- Stack the two strong layers with no observation slack.
  strong = strongInterpretabilityCompose layer layer (noSlack Bottom) any
    (noSlack Bottom) strongLayer strongLayer

-- If we observe the concrete computation immediately, both reports of false are admissible.
notStrong : StrongInterpretability composite (noSlack Bottom) → ⊥
-- Uniqueness of immediate observation would identify the two reports.
notStrong (unique , _) =
  observationAmbiguous (λ x y p → cong O.abstractState (isEmbedding→Inj (uniqueImmediateObservation→embedding composite unique) x y p))

-- The failure goes beyond ambiguity of states.
-- At concrete true, a change from setFlag to changedR would have
-- to clear the abstract flag. At concrete false, a change from
-- changedO to unset would do the same. Neither concrete identity lifts.
noRealizationLift : SkewImplementation.R composite [ setFlag , changedR ] → ⊥
-- The upper projection would clear a set bit.
noRealizationLift (((f , _) , _) , _) = f tt

-- The corresponding change of observation point also has no lift.
noObservationLift : SkewImplementation.O composite [ changedO , unset ] → ⊥
-- Its upper projection would again have to clear the flag.
noObservationLift (((f , _) , _) , _) = f tt

-- The concrete identity at true cannot be lifted between these starts.
realizationNotFullyFaithful : Functor.isFullyFaithful R.concreteLeg → ⊥
-- Invert the proposed equivalence on that identity.
realizationNotFullyFaithful ff = noRealizationLift (invEq (_ , ff setFlag changedR) (Category.id Bottom {true}))

-- The concrete identity at false cannot be lifted between these reports.
observationNotFullyFaithful : Functor.isFullyFaithful O.concreteLeg → ⊥
-- Full faithfulness would supply the forbidden observation lift.
observationNotFullyFaithful ff = noObservationLift (invEq (_ , ff changedO unset) (Category.id Bottom {false}))

-- A straight interpretation would also have to explain doing nothing
-- between two realization points over true. Going from setFlag to
-- changedR would have to clear the irreversible abstract flag.
bridgeNotWeaklyInterpretable :
  Straight.WeakInterpretability (SkewImplementation.bridge composite) → ⊥
-- Ask for a lift of the identity between the two realization points.
bridgeNotWeaklyInterpretable liftRun =
  PT.rec isProp⊥ (λ w → noRealizationLift (fst w))
    (liftRun (SkewImplementation.realizeAt composite setFlag)
             (SkewImplementation.realizeAt composite changedR)
             (Category.id Bottom {true}))

-- From a realization point to an observation point the lift is unique.
compositeFaithful : FaithfulInterpretability composite
-- Compose the faithful parts of the two identity guarantees.
compositeFaithful = faithfulInterpretabilityCompose layer layer any any
  (strongLayer .snd) (strongLayer .snd)

-- The abstract meaning of each such run is therefore determined.
compositeInterpretable : Interpretability composite
-- Forget uniqueness of the bridge run after projecting it.
compositeInterpretable = faithful→ordinary composite compositeFaithful

-- Returning immediately accounts for the incoming slack d.
readBack : Report.StrongSpotTrip composite any
-- Keep the concrete bit fixed and account for d above.
readBack (y , x , d , _) =
  (y , y , id , tt) , (((d , id) , id) , refl) , tt , refl , refl
  where id = Category.id Bottom {y}

-- Resuming instead carries out the observation advance on the concrete side.
resume : Resume.StrongSpotTrip composite any
-- Keep the abstract bit fixed and use d below.
resume (y , x , d , _) =
  (x , x , id , tt) , (((id , d) , id) , refl) , tt , refl , refl
  where id = Category.id Bottom {x}

-- Keep both advances and the lower bridge state. Now even the
-- two reports at false have distinct records.
open import Towers.Appendix.RetainingSlack

-- The record suffices for runs anywhere in the bridge.
embeddingsWithFlagSlack : Straight.StrongInterpretability (recorded flags flags)
-- Only the upper identity layer has to reconstruct a missing state.
embeddingsWithFlagSlack = strongRecord flags flags (Straight.strongInterpretabilityId {A = Bottom})

-- Away from roundtrips, forgetting the upper projection can erase
-- an event. Even two identity layers suffice.
module LostEvent where
  open import Towers.Examples.Fixtures.Events using (Events)
  open import Cubical.Categories.Span.Cospan using (composeViaCospan)
  private
    module K = Bridge (composeViaCospan (S.idSpan Events) (S.idSpan Events))

    -- Both layers start in sync. At the end the lower layer is still
    -- in sync with the common future. The upper slack records an event.
    start finish : K.B.ob
    start = ((tt , tt) , tt) , true , true
    finish = ((tt , tt) , tt) , false , true

    -- The lower run and the common future both record the event.
    -- The upper run can omit it or include it. A second occurrence
    -- leaves no trace in Events, so the final slack hides the difference.
    once twice : K.B [ start , finish ]
    once  = ((true  , false) , false) , refl
    twice = ((false , false) , false) , refl

  -- The shorter log keeps the lower run and the common future's advance.
  log : K.B [ start , finish ] → Events [ tt , tt ] × Events [ tt , tt ]
  log (((_ , g) , h) , _) = g , h

  -- With even the endpoints fixed, that log fails to determine the run.
  indistinguishable : (log once ≡ log twice) × ((once ≡ twice) → ⊥)
  -- The upper projections differ on whether the event occurred.
  indistinguishable = refl , λ p → true≢false (cong (λ g → g .fst .fst .fst) p)
