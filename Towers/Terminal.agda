module Towers.Terminal where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma
open import Towers.Counterexample
open import Towers.Implementation
open import Towers.Progress

-- The abstract system never advances. The single strict concrete step
-- reaches an invisible terminal state. Non-advancing steps preserve
-- observation and terminality, and relevance holds vacuously.
abstractMotion : Advancement Middle ℓ-zero
abstractMotion .Advancement.isAdvancing _ = ⊥
abstractMotion .Advancement.idIsNotAdvancing x = x
abstractMotion .Advancement.transˡ _ _ x = x
abstractMotion .Advancement.transʳ _ _ x = x

strict : Advancement Bottom ℓ-zero
strict .Advancement.isAdvancing {a} {b} _ = (Label a → ⊥) × Label b
strict .Advancement.idIsNotAdvancing (n , p) = n p
strict .Advancement.transˡ f g (n , p) = (λ x → n (f x)) , p
strict .Advancement.transʳ f g (n , p) = n , g p

module Example = Progress (upper I∘ lower) abstractMotion strict

preserves : Example.PreservesObservation
preserves {false} {false} _ _ o = o
preserves {false} {true} f no _ = tt , no ((λ x → x) , tt)
preserves {true} _ _ (_ , ())

relevant : Example.IsRelevant
relevant _ (_ , _ , ())

fails : Example.IsColive → ⊥
fails live = live (false , tt , tt) {true} (λ _ → tt)
  (λ { (_ , _ , (n , _)) → n tt }) .fst .snd

-- Even the diagram's additional A^s conclusion holds for non-advances.
open import Towers.Diagrams
diagram-preserves : Diagrams.Forward (upper I∘ lower)
  (λ {x} {y} f → Advancement.isAdvancing abstractMotion {x} {y} f → ⊥)
  (λ f → Advancement.isAdvancing strict f → ⊥)
diagram-preserves x f nf = preserves f nf (x .snd) , λ p → p
