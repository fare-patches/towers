{-
  A concrete flag can only be set. Observation accepts both states.
  Realization always produces the initialized state. Setting the flag
  permits resumption, while a counit would have to clear it.
-}
module Towers.Examples.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Categories.Functor.Base
import Cubical.Categories.Span.Base as S
open import Towers.Skew.Base
open import Towers.Skew.Adjunction
open import Towers.Skew.Resumption
open import Towers.Skew.Observation
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Counterexamples.Fixtures.Effects using (Silent)

private
  open SkewImplementation

  flag : SkewImplementation Silent Bottom
  flag .realize .S.Span.apex = Silent
  flag .realize .S.Span.left = 𝟙⟨ Silent ⟩
  flag .realize .S.Span.right .Functor.F-ob _ = true
  flag .realize .S.Span.right .Functor.F-hom _ _ = tt
  flag .realize .S.Span.right .Functor.F-id = refl
  flag .realize .S.Span.right .Functor.F-seq _ _ = refl
  flag .observe .S.Span.apex = Bottom
  flag .observe .S.Span.left = 𝟙⟨ Bottom ⟩
  flag .observe .S.Span.right .Functor.F-ob _ = tt
  flag .observe .S.Span.right .Functor.F-hom _ = tt
  flag .observe .S.Span.right .Functor.F-id = refl
  flag .observe .S.Span.right .Functor.F-seq _ _ = refl

observeNow : TotalObservation flag (λ _ → Unit)
observeNow c = c , (λ x → x) , tt , c , refl

resume : Resumption flag (λ _ → Unit)
resume c = tt , refl , (λ _ → tt) , tt

noReturn : CounitLag flag (λ _ → Unit) → ⊥
noReturn back = back false tt refl .fst tt
