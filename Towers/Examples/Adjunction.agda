{-
  For graph spans an ordinary adjunction O ⊣ R realizes transitions
  by transposing a request O c → a to a transition c → R a.
-}
module Towers.Examples.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Realization

open SkewImplementation
open TransitionRealization
open NaturalBijection

module _ {ℓ} {A C : Computation {ℓ}}
         (O : Functor C A) (R : Functor A C) (adj : O ⊣ R) where
  open _⊣_ adj

  graphs : SkewImplementation A C
  graphs .observe = S.span C (𝟙⟨ C ⟩) O
  graphs .realize = S.span A (𝟙⟨ A ⟩) R

  graphRealization : TransitionRealization graphs
  graphRealization .realizeTransition c a f = f ♭
  graphRealization .before h a f = sym (adjNatInC' f h)
  graphRealization .after c k f = adjNatInD f k
