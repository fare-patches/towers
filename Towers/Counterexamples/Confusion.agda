{-
  Confusion of effects violates faithfulness. The concrete leg sends
  both the event and the identity to the same concrete transition.
  Vary the abstract leg to distinguish ambiguity from redundancy.
-}
module Towers.Counterexamples.Confusion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (snd; _,_)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Implementation using (IsFullyFaithful; IsSound)
open import Towers.Structural
open import Towers.Counterexamples.Effects

erase : Functor Effects Silent
erase .Functor.F-ob x = x
erase .Functor.F-hom _ = tt
erase .Functor.F-id = refl
erase .Functor.F-seq _ _ = refl

-- The concrete leg even has chosen lifts, but φ distinguishes them.
ambiguous = S.span Effects 𝟙⟨ Effects ⟩ erase

full : IsFull ambiguous
full = forget-choice ambiguous (λ _ _ _ → true , refl)

ambiguous-meaning : Meaning.IsLocallyInjective ambiguous → ⊥
ambiguous-meaning d = true≢false (d true false refl)

-- Same concrete leg, now φ agrees on its fibers without j being faithful.
agreed = S.span Effects erase erase

nonfaithful : Functor.isFaithful erase → ⊥
nonfaithful faithful = true≢false (faithful tt tt true false refl)

locallyInjective : Meaning.IsLocallyInjective agreed
locallyInjective _ _ _ = refl

-- Fullness and agreement still allow distinct lifts.
notFullyFaithful : IsFullyFaithful agreed → ⊥
notFullyFaithful h = nonfaithful (fullyFaithful→faithful agreed h)

interpretation = Meaning.Descent.meaning agreed full locallyInjective

ambiguous-notSound : IsSound ambiguous → ⊥
ambiguous-notSound h = nonfaithful (fullyFaithful→faithful ambiguous (h .snd))

agreed-notSound : IsSound agreed → ⊥
agreed-notSound h = notFullyFaithful (h .snd)
