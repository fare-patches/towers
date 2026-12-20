{-
  Confusion of effects violates faithfulness. The concrete leg sends
  both the event and the identity to the same concrete transition.
  Vary the abstract leg to distinguish ambiguity from redundancy.
  Conversely, erasing the event on the abstract side is sound.
  Each concrete transition still determines exactly one lift.
-}
module Towers.Counterexamples.Confusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span as S
open import Towers.Soundness using (isSound)
open import Towers.Structural
open import Towers.Interpretation using (module Meaning)
open import Towers.Counterexamples.Fixtures.Effects

private
  erase : Functor Effects Silent
  erase .Functor.F-ob x = x
  erase .Functor.F-hom _ = tt
  erase .Functor.F-id = refl
  erase .Functor.F-seq _ _ = refl

  -- The concrete leg even has chosen lifts, but φ distinguishes them.
  ambiguous = S.span Effects 𝟙⟨ Effects ⟩ erase

-- The machine may handle an internal event without changing
-- anything in the abstract computation.
silentEvent = S.span Effects erase 𝟙⟨ Effects ⟩

silentEventSound : isSound silentEvent
silentEventSound _ _ = idEquiv _ .snd

full : isFull ambiguous
full = forgetChoice ambiguous (λ _ _ _ → true , refl)

ambiguousMeaning : isLocallyInjective ambiguous → ⊥
ambiguousMeaning d = true≢false (d true false refl)

private
  -- Same concrete leg, now φ agrees on its fibers without j being faithful.
  agreed = S.span Effects erase erase

nonfaithful : Functor.isFaithful erase → ⊥
nonfaithful faithful = true≢false (faithful tt tt true false refl)

locallyInjective : isLocallyInjective agreed
locallyInjective _ _ _ = refl

-- Fullness and agreement still allow distinct lifts.
notFullyFaithful : isFullyFaithful agreed → ⊥
notFullyFaithful h = nonfaithful (fullyFaithful→faithful agreed h)

interpretation = Meaning.Descent.meaning agreed full locallyInjective

ambiguousNotSound : isSound ambiguous → ⊥
ambiguousNotSound h = nonfaithful (fullyFaithful→faithful ambiguous h)

agreedNotSound : isSound agreed → ⊥
agreedNotSound h = notFullyFaithful h
