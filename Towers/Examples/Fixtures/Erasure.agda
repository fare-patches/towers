{-
  Forget every state and every effect of a computation. In the
  other direction we can use one state to record a monoid of
  effects, such as the number of complete turns or jobs done.
-}
module Towers.Examples.Fixtures.Erasure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Algebra.Monoid using (Monoid; MonoidStr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant using (Constant)
open import Cubical.Categories.Instances.Terminal using (TerminalCategory)
open import Cubical.Categories.Span.Base using (span)
open import Towers.Straight.Base

module _ {ℓ} where
  Unit : Computation {ℓ}
  Unit = TerminalCategory

  -- Every concrete run means doing nothing in the sole abstract state.
  implementsUnit : (C : Computation {ℓ}) → StraightImplementation Unit C
  -- Give every concrete state and transition the sole possible meaning.
  implementsUnit C = span C (Constant C Unit tt*) 𝟙⟨ C ⟩

module Effects {ℓ} (M : Monoid ℓ) where
  open MonoidStr (snd M)

  -- Make monoid elements the runs at one state and multiplication sequencing.
  oneState : Computation {ℓ}
  oneState .Category.ob = Unit*
  oneState .Category.Hom[_,_] _ _ = fst M
  oneState .Category.id = ε
  oneState .Category._⋆_ = _·_
  oneState .Category.⋆IdL = ·IdL
  oneState .Category.⋆IdR = ·IdR
  oneState .Category.⋆Assoc x y z = sym (·Assoc x y z)
  oneState .Category.isSetHom = is-set
