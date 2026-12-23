{-
  The dancer faces left at every safe point. The abstract transition
  counts how many complete turns she made. The machine remembers
  nothing at all, so any count explains its only transition.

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
  implementedByUnit = converseSpan (implementsUnit oneState)

  always : fst M → SplitWeakInterpretability implementedByUnit
  always m _ _ f = m , isSetUnit* tt* tt* refl f

  weak : WeakInterpretability implementedByUnit
  weak = splitWeak→weak implementedByUnit (always ε)

  agreement : Interpretability implementedByUnit → isProp (fst M)
  agreement (_ , agree) x y = agree {tt*} {tt*} x y refl

open Erase NatMonoid

oneTurn : SplitWeakInterpretability implementedByUnit
oneTurn = always 1

notInterpretable : Interpretability implementedByUnit → ⊥
notInterpretable ordinary = znots (agreement ordinary 0 1)

-- Counting the parts gives two turns. Counting their composite gives one.
inconsistent : (f g : Unit [ tt* , tt* ]) →
  (fst (oneTurn tt* tt* f) ⋆⟨ oneState ⟩ fst (oneTurn tt* tt* g)) ≡
    fst (oneTurn tt* tt* (f ⋆⟨ Unit ⟩ g)) → ⊥
inconsistent f g eq = znots (cong predℕ (sym eq))
