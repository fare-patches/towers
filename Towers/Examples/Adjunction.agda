{-
  For graph spans the direction of the ordinary adjunction follows
  from execution. A request O c → a transposes to a transition c → R a.
-}
module Towers.Examples.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint using (module NaturalBijection)
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Execution

open SkewImplementation
open RequestExecution
open NaturalBijection

module _ {ℓ} {A C : Computation {ℓ}}
         (O : Functor C A) (R : Functor A C) (adj : O ⊣ R) where
  open _⊣_ adj

  graphs : SkewImplementation A C
  graphs .observe = S.span C (𝟙⟨ C ⟩) O
  graphs .realize = S.span A (𝟙⟨ A ⟩) R

  execute : RequestExecution graphs
  execute .run c a f = f ♭
  execute .before h a f = sym (adjNatInC' f h)
  execute .after c k f = adjNatInD f k
