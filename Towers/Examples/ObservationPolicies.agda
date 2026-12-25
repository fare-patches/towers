{-
  Two observers can each have a unique answer and still disagree.
  Start with a clear flag and take no concrete steps. One observer
  reads false immediately. Another finishes a pending store in
  the intermediate computation and reads true. Both policies give
  strong interpretation when used separately.

  Allow both reports and we lose uniqueness. Require a clear flag
  instead and we keep uniqueness, but once the flag is set we
  cannot observe at all. Strong interpretation alone does not
  promise an answer.

  Compare Examples.ObservationWitnesses, where two observations
  differ only in the evidence they carry.
-}
module Towers.Examples.ObservationPolicies where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; true≢false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
open import Cubical.Categories.Category
open import Towers.Examples.Fixtures.Return using (Bottom; Label)
open import Towers.Straight.Base
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Appendix.Totality using (TotalObservationReachability)
import Towers.Skew.Composition as C
open import Towers.Skew.Interpretability
open import Towers.Straight.AsSkew using (fromStraight; strongInterpretabilityId; uniqueImmediateObservation→embedding)

private
  layer = fromStraight (idImpl Bottom)
  strongLayer = strongInterpretabilityId Bottom

  -- Here a transition is determined by its endpoints. Thus we can
  -- specify slack by saying where the flag must end up.
  policy : (Bool → Bool) → Test Bottom
  policy choose {x} {y} _ = choose x ≡ y

  now finish either : Test Bottom
  now = policy (λ x → x)
  finish = policy (λ _ → true)
  either _ = Unit

  idle = Category.id Bottom {false}
  -- The only nonempty change available from the clear state.
  setFlag : Bottom [ false , true ]
  setFlag = λ ()

  module Stack (up : Test Bottom) where
    composite = C.Stack.stack layer layer up now
    open SkewImplementation composite public using (R; O)
    faithful = faithfulInterpretabilityCompose layer layer up now (strongLayer .snd) (strongLayer .snd)
    report = interpret composite (faithful→ordinary composite faithful)

    -- The same starting witness and the very same concrete identity
    -- are used in all three cases.
    start : R.ob
    -- Start with both layers at false.
    start = false , false , idle , refl

    -- Choose a report b reachable by the permitted intermediate slack.
    stop : ∀ {b} (slack : Bottom [ false , b ]) → up {false} {b} slack → O.ob
    stop {b} slack ok = false , b , slack , ok

  -- All flag transitions with the same endpoints agree.
  flagProp : ∀ b → isProp (Label b)
  -- The labels are empty or have a single inhabitant.
  flagProp false = isProp⊥
  flagProp true = isPropUnit

  -- The policy fixes the next flag. The return to the concrete computation
  -- uses no slack. Once the two flags are fixed, the transition
  -- and the evidence that it passes the test are unique.
  uniquePolicy : (choose : Bool → Bool) → UniqueNextObservation layer (policy choose)
  -- Identify both reported bits with choose c. The remaining data
  -- are unique once those bits agree.
  uniquePolicy choose c x y =
    Σ≡Prop (λ _ → isPropΣ (isPropΠ λ _ → flagProp _) λ _ → isSetBool _ _)
      (sym (x .snd .snd) ∙ y .snd .snd)

  -- A policy may ask for an unreachable state. Uniqueness suffices.
  fixedPolicy : (choose : Bool → Bool) →
    StrongInterpretability (Stack.composite (policy choose))
      (noSlack Bottom)
  -- Combine the chosen upper policy with immediate observation below.
  fixedPolicy choose =
    strongInterpretabilityCompose layer layer (policy choose) now
      (noSlack Bottom)
      (uniquePolicy choose , strongLayer .snd) strongLayer

module ReadNow where
  open Stack now
  -- Reading immediately gives a unique observation.
  strong : StrongInterpretability composite (noSlack Bottom)
  -- Choose the current bit at every state.
  strong = fixedPolicy (λ x → x)

  -- An idle run from false still reads false.
  reportsFalse : report start (stop {false} idle refl) idle ≡ idle
  -- Evaluate the report with empty intermediate slack.
  reportsFalse = refl

module FinishStore where
  open Stack finish
  -- Finishing the store also gives a unique observation.
  strong : StrongInterpretability composite (noSlack Bottom)
  -- Require true at the upper endpoint.
  strong = fixedPolicy (λ _ → true)

  -- The very same idle concrete run now reads true.
  reportsTrue : report start (stop {true} setFlag refl) idle ≡ setFlag
  -- Evaluate the report with the store as intermediate slack.
  reportsTrue = refl

-- A fixed choice can be impossible. No amount of extra work can
-- clear the flag to meet this observation policy.
module RequireClear where
  open Stack (policy (λ _ → false))
  -- Requiring false gives uniqueness even where observation is impossible.
  strong : StrongInterpretability composite (noSlack Bottom)
  -- Apply fixedPolicy with the constant false function.
  strong = fixedPolicy (λ _ → false)

  -- No concrete allowance can make this policy usable from true.
  noObservation : (S : Test Bottom) → NextObservation composite S true → ⊥
  -- Both advances preserve true, contradicting the required false.
  noObservation S ((_ , b , d , p) , f , _) = subst Label (sym p) (d (f tt))

module AllowEither where
  open Stack either

  readNow finishStore : O.ob
  readNow = stop {false} idle tt
  finishStore = stop {true} setFlag tt

  -- The empty advance supports the old value.
  reportsFalse : report start readNow idle ≡ idle
  -- Use readNow as the endpoint.
  reportsFalse = refl

  -- The store supports the new value.
  reportsTrue : report start finishStore idle ≡ setFlag
  -- Use finishStore instead, keeping the same concrete run.
  reportsTrue = refl

  -- Reading immediately always works, even when we have another choice.
  total : TotalObservationReachability layer either
  -- Choose the empty advance at each state.
  total c = c , Category.id Bottom , tt

  -- Allowing either report fails the upper uniqueness premise already.
  ambiguousSlack : UniqueNextObservation layer either → ⊥
  -- Compare the identity and the store at false.
  ambiguousSlack next =
    true≢false (cong fst (next false (true , setFlag , tt) (false , idle , tt)))

  -- Even with no concrete slack the stack has two immediate reports.
  notStrong : StrongInterpretability composite (noSlack Bottom) → ⊥
  -- Uniqueness would identify their observation points and hence their bits.
  notStrong (unique , _) =
    true≢false (cong O.abstractState
      (isEmbedding→Inj (uniqueImmediateObservation→embedding composite unique) finishStore readNow refl))

  -- Keep the very same composite, including both observations of false.
  -- Require the concrete computation to finish the store before we observe it.
  -- At true the intermediate layer can only report true.
  alwaysFinish : TotalObservationReachability composite finish
  -- Set the concrete bit and leave the intermediate bit unchanged.
  alwaysFinish c = (true , true , (λ x → x) , tt) , (λ _ → tt) , refl

  private
    -- Every observation admitted by finish agrees with this one.
    forced : ∀ c (x : NextObservation composite finish c) → alwaysFinish c ≡ x
    -- The concrete endpoint must be true and the intermediate bit
    -- cannot decrease. Only proofs between fixed endpoints remain.
    forced c ((false , _) , _ , p) = Cubical.Data.Empty.rec (true≢false p)
    forced c ((true , false , d , _) , _) = Cubical.Data.Empty.rec (d tt)
    forced c ((true , true , d , tt) , f , p) i =
      (true , true , isPropΠ (λ _ → isPropUnit) (λ x → x) d i , tt) ,
      isPropΠ (λ _ → isPropUnit) (λ _ → tt) f i , isSetBool _ _ refl p i

  -- Requiring the store on the outside restores strong interpretation.
  strongAfterStore : StrongInterpretability composite finish
  -- Use forced for uniqueness and keep the original faithful lifts.
  strongAfterStore = (λ c → isContr→isProp (alwaysFinish c , forced c)) , faithful
