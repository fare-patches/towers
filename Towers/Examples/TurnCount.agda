{-
  The dancer faces left at every safe point. The abstract transition
  counts how many complete turns she made. The concrete run
  records nothing, so any count explains it.

  We can always answer “one turn”. Asked twice, we account for two
  turns. Asked once about the same two runs taken together, we still
  answer “one turn”. Even sticking to the same SplitWeakInterpretability
  strategy needn't give consistent answers.

  The same construction works for any monoid of abstract effects.
  Ordinary Interpretability would force all those effects to agree.
-}
module Towers.Examples.TurnCount where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit*; tt*; isSetUnit*)
open import Cubical.Data.Nat using (znots; predℕ)
open import Cubical.Algebra.Monoid using (Monoid; MonoidStr)
open import Cubical.Algebra.Monoid.Instances.Nat using (NatMonoid)
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Straight.Base
open import Towers.Straight.Interpretability
open import Towers.Examples.Trivial using (Unit; implementsUnit)

module Erase {ℓ} (M : Monoid ℓ) where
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

  -- The bridge records the entire abstract effect. Unit erases it.
  implementedByUnit : StraightImplementation oneState Unit
  -- Reverse the implementation that forgets the monoid.
  implementedByUnit = converseSpan (implementsUnit oneState)

  -- Any fixed monoid element explains every concrete run.
  always : fst M → SplitWeakInterpretability implementedByUnit
  -- The sole concrete hom-set identifies its image with the given run.
  always m _ _ f = m , isSetUnit* tt* tt* refl f

  -- Hence an explanation always exists.
  weak : WeakInterpretability implementedByUnit
  -- Choose the monoid unit and forget the choice.
  weak = splitWeak→weak implementedByUnit (always ε)

  -- Agreement of all explanations forces all monoid elements to coincide.
  agreement : Interpretability implementedByUnit → isProp (fst M)
  -- Their images in Unit agree automatically.
  agreement (_ , agree) x y = agree {tt*} {tt*} x y refl

open Erase NatMonoid

-- Always explain the run as one turn, even for the empty run.
oneTurn : SplitWeakInterpretability implementedByUnit
oneTurn = always 1

-- Ordinary interpretability fails for natural turn counts.
notInterpretable : Interpretability implementedByUnit → ⊥
-- Compare the explanations zero and one.
notInterpretable ordinary = znots (agreement ordinary 0 1)

-- Counting the parts gives two turns. Counting their composite gives one.
inconsistent : (f g : Unit [ tt* , tt* ]) →
  (fst (oneTurn tt* tt* f) ⋆⟨ oneState ⟩ fst (oneTurn tt* tt* g)) ≡
    fst (oneTurn tt* tt* (f ⋆⟨ Unit ⟩ g)) → ⊥
-- Taking predecessors of the alleged equality would identify zero and one.
inconsistent f g eq = znots (cong predℕ (sym eq))
