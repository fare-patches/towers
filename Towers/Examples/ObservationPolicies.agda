{-
  Stack two identity layers for a flag that can be set but never
  cleared. Keep realization immediate. Change only when we observe.
  Reading the flag now and always finishing the store before reading
  it are both strongly interpretable policies. Allowing either choice loses
  strong interpretability, although each choice still gives a unique answer.

  Start with the flag unset. The machine does nothing. Reading now
  reports false. Finishing the store in the middle computation reports
  true. A fixed policy needs no record of this choice. If the
  debugger decides afresh each time, we must keep its decision.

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
open import Towers.Counterexamples.Fixtures.Return using (Bottom; Label)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Slack using (identitySlack)
open import Towers.Skew.Interpretability.UniqueSlack
open import Towers.Skew.Pair
open import Towers.Skew.Composition using (module Budgeted)
open import Towers.Skew.Trips
open import Towers.Skew.Interpretability.ForPair
open import Towers.Skew.Interpretability.Aligned
open import Towers.Skew.Interpretability.Composition
open import Towers.Skew.Interpretability.Strong
open import Towers.Skew.Interpretability.StrongComposition

private
  layer = aligned (idImpl Bottom)
  rel = alignedCorrespondence (idImpl Bottom)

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
    open Budgeted layer layer up now public using (composite)
    open DirectionalSkewView composite public
    correspondence = compositeCorrespondence layer layer up now rel rel

    -- The same starting witness and the very same machine identity
    -- are used in all three cases.
    start : R.ob
    start = (((false , false) , idle) , refl)

    stop : ∀ {b} (slack : Bottom [ false , b ]) → up {false} {b} slack → O.ob
    stop {b} slack ok = (((false , b) , slack) , ok)

    -- The lower layer reports the identity. The upper layer
    -- accounts for that identity followed by the chosen slack.
    report : ∀ {b} (slack : Bottom [ false , b ]) (ok : up {false} {b} slack) →
      correspondence start (stop {b} slack ok) slack idle
    report slack ok = idle , (idle , refl , refl) , (slack , refl , refl)

  -- All flag transitions with the same endpoints agree.
  flagProp : ∀ b → isProp (Label b)
  flagProp false = isProp⊥
  flagProp true = isPropUnit

  -- The policy fixes the next flag. The return to the machine
  -- uses no slack. Once the two flags are fixed, the transition
  -- and the evidence that it passes the test are unique.
  uniquePolicy : (choose : Bool → Bool) → UniqueSlack layer (policy choose) now
  uniquePolicy choose .fst c x y =
    Σ≡Prop (λ _ → isPropΣ (isPropΠ λ _ → flagProp _) λ _ → isSetBool _ _)
      (sym (x .snd .snd) ∙ y .snd .snd)
  uniquePolicy choose .snd c x y =
    Σ≡Prop (λ _ → isPropΣ (isPropΠ λ _ → flagProp _) λ _ → isSetBool _ _)
      (x .snd .snd ∙ sym (y .snd .snd))

  -- A policy may ask for an unreachable state. Uniqueness suffices.
  fixedPolicy : (choose : Bool → Bool) →
    StrongInterpretability (Stack.composite (policy choose))
      (Stack.correspondence (policy choose)) (identitySlack Bottom) (identitySlack Bottom)
  fixedPolicy choose =
    strongInterpretabilityCompose layer layer (policy choose) now
      (identitySlack Bottom) (identitySlack Bottom) rel rel
      (((strongInterpretabilityId Bottom .fst .fst) , uniquePolicy choose) ,
        faithfulInterpretabilityId Bottom)
      (strongInterpretabilityId Bottom)

module ReadNow where
  open Stack now
  strong : StrongInterpretability composite correspondence (identitySlack Bottom) (identitySlack Bottom)
  strong = fixedPolicy (λ x → x)

  reportsFalse : correspondence start (stop {false} idle refl) idle idle
  reportsFalse = report {false} idle refl

module FinishStore where
  open Stack finish
  strong : StrongInterpretability composite correspondence (identitySlack Bottom) (identitySlack Bottom)
  strong = fixedPolicy (λ _ → true)

  reportsTrue : correspondence start (stop {true} setFlag refl) setFlag idle
  reportsTrue = report {true} setFlag refl

module AllowEither where
  open Stack either

  faithful : FaithfulInterpretability composite correspondence
  faithful = faithfulInterpretabilityCompose layer layer either now rel rel
    (faithfulInterpretabilityId Bottom) (faithfulInterpretabilityId Bottom)

  readNow finishStore : O.ob
  readNow = stop {false} idle tt
  finishStore = stop {true} setFlag tt

  reportsFalse : correspondence start readNow idle idle
  reportsFalse = report {false} idle tt

  reportsTrue : correspondence start finishStore setFlag idle
  reportsTrue = report {true} setFlag tt

  -- Allowing either report fails the upper premise already.
  ambiguousSlack : UniqueSlack layer either now → ⊥
  ambiguousSlack (next , _) =
    true≢false (cong fst (next false (true , setFlag , tt) (false , idle , tt)))

  notStrong : ∀ {up down : Test Bottom} → StrongInterpretability composite correspondence up down → ⊥
  notStrong (((_ , unique) , _) , _) =
    true≢false (cong O.abstractState (isEmbedding→Inj unique finishStore readNow refl))
