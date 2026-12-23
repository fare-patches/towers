{-
  Confusion of transitions violates faithfulness. The concrete leg sends
  both the event and the identity to the same concrete transition.
  Vary the abstract leg to distinguish ambiguity from redundancy.
  If both legs erase the event, we can still recover the abstract
  transition. The event is then just an unused bit on a lift.
  If only the abstract leg erases it, even the lift is unique.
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
open import Cubical.Categories.Span.Descent using (module Descent)
open import Towers.Straight.Interpretability using (Interpretability; FaithfulInterpretability; WeakInterpretability)
open import Cubical.Categories.Span.Relation using (isLocallyLeftUnique)
open import Cubical.Categories.Functor.Properties using (isFullyFaithful→Faithful)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Towers.Counterexamples.Fixtures.Events

private
  erase : Functor Events Silent
  erase .Functor.F-ob x = x
  erase .Functor.F-hom _ = tt
  erase .Functor.F-id = refl
  erase .Functor.F-seq _ _ = refl

  -- The concrete leg even has chosen lifts, but φ distinguishes them.
  ambiguous = S.span Events 𝟙⟨ Events ⟩ erase

-- The machine may handle an internal event without changing
-- anything in the abstract computation.
silentEvent = S.span Events erase 𝟙⟨ Events ⟩

silentEventFullyFaithful : Functor.isFullyFaithful (S.Span.right silentEvent)
silentEventFullyFaithful _ _ = idEquiv _ .snd

full : Functor.isFull erase
full _ _ _ = ∣ true , refl ∣₁

ambiguousMeaning : isLocallyLeftUnique ambiguous → ⊥
ambiguousMeaning d = true≢false (d true false refl)

private
  -- Same concrete leg, now φ agrees on its fibers without j being faithful.
  agreed = S.span Events erase erase

nonfaithful : Functor.isFaithful erase → ⊥
nonfaithful faithful = true≢false (faithful tt tt true false refl)

locallyInjective : isLocallyLeftUnique agreed
locallyInjective _ _ _ = refl

-- Fullness and agreement still allow distinct lifts.
notFullyFaithful : Functor.isFullyFaithful erase → ⊥
notFullyFaithful h = nonfaithful (isFullyFaithful→Faithful {F = erase} h)

interpretation = Descent.descend agreed full locallyInjective

-- Existence alone leaves the abstract event undecided.
weakOnly : WeakInterpretability ambiguous
weakOnly = full

ambiguousNotInterpretable : Interpretability ambiguous → ⊥
ambiguousNotInterpretable (_ , agree) = ambiguousMeaning agree

-- Agreement allows the unused bit. Faithful interpretability forbids it.
interpretable : Interpretability agreed
interpretable = full , locallyInjective

notFaithful : FaithfulInterpretability agreed → ⊥
notFaithful = notFullyFaithful
