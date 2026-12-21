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
open import Cubical.Functions.Embedding using (injEmbedding; isEmbedding→Inj)
open import Cubical.Categories.Category
open import Towers.Counterexamples.Fixtures.Return using (Bottom; Label)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Trips
open import Towers.Skew.Interpretability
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

  -- The policy determines the upper state from the lower one.
  -- A policy may ask for an unreachable state. Strong interpretability alone
  -- does not imply totality. Both policies below admit a return.
  fixedPolicy : (choose : Bool → Bool) →
    StrongInterpretability (Stack.composite (policy choose))
      (Stack.correspondence (policy choose))
  fixedPolicy choose = strongInterpretabilityCompose layer layer (policy choose) now rel rel
    (faithfulInterpretabilityId Bottom) (strongInterpretabilityId Bottom)
    (injEmbedding isSetBool (λ {w} {v} p →
       same {λ x → x} {w} {v} (w .snd ∙ p ∙ sym (v .snd)) p) ,
     injEmbedding isSetBool (λ {w} {v} p →
       same {choose} {w} {v} p (sym (w .snd) ∙ cong choose p ∙ v .snd)))
    where
    -- Once both flag values agree, the slack and its proof agree too.
    same : ∀ {f : Bool → Bool} {x y : Stack.O.ob (policy f)} →
      x .fst .fst .fst ≡ y .fst .fst .fst →
      x .fst .fst .snd ≡ y .fst .fst .snd → x ≡ y
    same p q = Σ≡Prop (λ _ → isSetBool _ _)
      (Σ≡Prop (λ _ → isPropΠ λ _ → flagProp _) (ΣPathP (p , q)))

module ReadNow where
  open Stack now
  strong : StrongInterpretability composite correspondence
  strong = fixedPolicy (λ x → x)

  reportsFalse : correspondence start (stop {false} idle refl) idle idle
  reportsFalse = report {false} idle refl

module FinishStore where
  open Stack finish
  strong : StrongInterpretability composite correspondence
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

  notStrong : StrongInterpretability composite correspondence → ⊥
  notStrong ((_ , unique) , _) =
    true≢false (cong O.abstractState (isEmbedding→Inj unique finishStore readNow refl))
