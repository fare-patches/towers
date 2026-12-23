{-
  Stack two identity layers for a flag that can be set but never
  cleared. Keep realization immediate. Change only when we observe.
  Reading the flag now and always finishing the store before reading
  it are both strongly interpretable policies. Allowing either choice
  in the middle layer makes immediate observation of the machine ambiguous.

  Start with the flag unset. The machine does nothing. Reading now
  reports false. Finishing the store in the middle computation reports
  true. With a fixed policy we can reconstruct the answer. If we
  decide afresh each time, we must keep the decision to replay it.

  Requiring the flag to be clear gives at most one answer, too.
  Once the flag is set there is no such observation. Strong
  interpretability alone cannot promise that we can observe.

  Contrast Examples.ObservationWitnesses. There the extra bit changes
  only the witness. Here the choice changes the abstract result.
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
  setFlag : Bottom [ false , true ]
  setFlag = λ ()

  module Stack (up : Test Bottom) where
    composite = C.Stack.stack layer layer up now
    open SkewImplementation composite public using (R; O)
    faithful = stackFaithfulInterpretability layer layer up now (strongLayer .snd) (strongLayer .snd)
    report = interpret composite (faithful→ordinary composite faithful)

    -- The same starting witness and the very same machine identity
    -- are used in all three cases.
    start : R.ob
    start = false , false , idle , refl

    stop : ∀ {b} (slack : Bottom [ false , b ]) → up {false} {b} slack → O.ob
    stop {b} slack ok = false , b , slack , ok

  -- All flag transitions with the same endpoints agree.
  flagProp : ∀ b → isProp (Label b)
  flagProp false = isProp⊥
  flagProp true = isPropUnit

  -- The policy fixes the next flag. The return to the machine
  -- uses no slack. Once the two flags are fixed, the transition
  -- and the evidence that it passes the test are unique.
  uniquePolicy : (choose : Bool → Bool) → UniqueNextObservation layer (policy choose)
  uniquePolicy choose c x y =
    Σ≡Prop (λ _ → isPropΣ (isPropΠ λ _ → flagProp _) λ _ → isSetBool _ _)
      (sym (x .snd .snd) ∙ y .snd .snd)

  -- A policy may ask for an unreachable state. Uniqueness suffices.
  fixedPolicy : (choose : Bool → Bool) →
    StrongInterpretability (Stack.composite (policy choose))
      (noSlack Bottom)
  fixedPolicy choose =
    stackStrongInterpretability layer layer (policy choose) now
      (noSlack Bottom)
      (uniquePolicy choose , strongLayer .snd) strongLayer

module ReadNow where
  open Stack now
  strong : StrongInterpretability composite (noSlack Bottom)
  strong = fixedPolicy (λ x → x)

  reportsFalse : report start (stop {false} idle refl) idle ≡ idle
  reportsFalse = refl

module FinishStore where
  open Stack finish
  strong : StrongInterpretability composite (noSlack Bottom)
  strong = fixedPolicy (λ _ → true)

  reportsTrue : report start (stop {true} setFlag refl) idle ≡ setFlag
  reportsTrue = refl

-- A fixed choice can be impossible. Even unlimited extra machine
-- work cannot clear the flag to meet this observation policy.
module RequireClear where
  open Stack (policy (λ _ → false))
  strong : StrongInterpretability composite (noSlack Bottom)
  strong = fixedPolicy (λ _ → false)

  noObservation : (S : Test Bottom) → NextObservation composite S true → ⊥
  noObservation S ((_ , b , d , p) , f , _) = subst Label (sym p) (d (f tt))

module AllowEither where
  open Stack either

  readNow finishStore : O.ob
  readNow = stop {false} idle tt
  finishStore = stop {true} setFlag tt

  reportsFalse : report start readNow idle ≡ idle
  reportsFalse = refl

  reportsTrue : report start finishStore idle ≡ setFlag
  reportsTrue = refl

  -- Reading immediately always works, even when we have another choice.
  total : TotalObservationReachability layer either
  total c = c , Category.id Bottom , tt

  -- Allowing either report fails the upper uniqueness premise already.
  ambiguousSlack : UniqueNextObservation layer either → ⊥
  ambiguousSlack next =
    true≢false (cong fst (next false (true , setFlag , tt) (false , idle , tt)))

  notStrong : StrongInterpretability composite (noSlack Bottom) → ⊥
  notStrong (unique , _) =
    true≢false (cong O.abstractState
      (isEmbedding→Inj (uniqueImmediateObservation→embedding composite unique) finishStore readNow refl))

  -- Keep the very same composite, including both observations of false.
  -- Require the machine to finish the store before we observe it.
  -- At true the middle layer can only report true.
  alwaysFinish : TotalObservationReachability composite finish
  alwaysFinish c = (true , true , (λ x → x) , tt) , (λ _ → tt) , refl

  private
    forced : ∀ c (x : NextObservation composite finish c) → alwaysFinish c ≡ x
    forced c ((false , _) , _ , p) = Cubical.Data.Empty.rec (true≢false p)
    forced c ((true , false , d , _) , _) = Cubical.Data.Empty.rec (d tt)
    forced c ((true , true , d , tt) , f , p) i =
      (true , true , isPropΠ (λ _ → isPropUnit) (λ x → x) d i , tt) ,
      isPropΠ (λ _ → isPropUnit) (λ _ → tt) f i , isSetBool _ _ refl p i

  strongAfterStore : StrongInterpretability composite finish
  strongAfterStore = (λ c → isContr→isProp (alwaysFinish c , forced c)) , faithful
