{-
  This generic category lemma can move to Cubical when it has a user there.
  Join paths of transitions when the source moves first and the target
  moves second. The result moves both endpoints simultaneously.
-}
module Towers.Paths where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category

module _ {ℓ ℓ'} (M : Category ℓ ℓ') where
  stitch : ∀ {a b c d} (p : a ≡ b) (q : c ≡ d)
   {f : M [ a , c ]} {g : M [ b , c ]} {h : M [ b , d ]} →
   PathP (λ i → M [ p i , c ]) f g →
   PathP (λ i → M [ b , q i ]) g h →
   PathP (λ i → M [ p i , q i ]) f h
  stitch p q {g = g} s t i =
    comp (λ k → M [ p (i ∨ ~ k) , q (i ∧ k) ])
      (λ k → λ { (i = i0) → s (~ k) ; (i = i1) → t k }) g
