{-
  The flag example in Counterexamples.IdentityLayer also defeats
  recovery in both directions with an idle abstract budget.

  Experimental. The computational motivation remains insufficient.
  Open question. Would a bisimulation have to match the flag change
  allowed by the intermediate slack? Which crossings would relate the
  resulting states?
-}
module Towers.Experiments.Adjunction.IdentityLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Categories.Functor.Base
open import Towers.Test
open import Towers.Experiments.Independent.Pair
open import Towers.Counterexamples.Fixtures.Return using (Bottom; Label)
open import Towers.Counterexamples.IdentityLayer using (module FlagLayer)
open FlagLayer
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Foundations.Equiv using (idEquiv)
open import Towers.Experiments.Adjunction.Base
open import Towers.Experiments.Adjunction.AlignedAdjunction

-- Each identity layer translates exactly. In the composite we may
-- observe true from false, yet choose false as the destination.
-- Interpreting the concrete identity would have to clear the flag
-- unless the abstract advance itself is allowed to set it.
flagAdjunction : AdjunctionUpToSimple layer idle idle
  (𝟙⟨ Bottom ⟩) (idTrans (𝟙⟨ Bottom ⟩))
flagAdjunction = alignedAdjunction flags (λ _ _ → idEquiv _ .snd)
  (𝟙⟨ Bottom ⟩) (idTrans (𝟙⟨ Bottom ⟩)) (λ _ _ → idEquiv _ .snd)
  idle idle (λ _ → refl) (λ _ → refl)

private
  open DirectionalSkewView B.composite using (R)
  unset : R.ob
  unset = (((false , false) , (λ x → x)) , tt)

-- Even a concrete identity needs an abstract explanation. Starting
-- at true and ending at an unchanged false would reverse the flag.
noIdleAdjunction : {S : Test Bottom} {T : Functor R R}
  {δ : NatTrans (𝟙⟨ R ⟩) T} →
  AdjunctionUpToSimple B.composite idle S T δ → ⊥
noIdleAdjunction e =
  subst Label (sym (abstractSimple e unset))
    (interpretTransition e changed unset (λ x → x) tt)
  where open AdjunctionUpToSimple
