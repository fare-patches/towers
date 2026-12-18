{-
  The raw unit and associativity laws are span isomorphisms.
  Passing to the homotopy category makes them equations of morphisms.
-}
module Towers.Laws where

open import Towers.Implementation public
  using (System) renaming (Implementation to Span; _I⋆_ to seq)
open import Towers.Implementation using (IdImpl)
open import Cubical.Categories.Span.Properties public using ()
  renaming (composeSpan-idL to left; composeSpan-idR to right;
            composeSpan-assoc to assoc)
open import Cubical.Categories.Span.Bicategory public using ()
  renaming (Spans to ImplementationBicategory;
            SpanCategory to ImplementationCategory)

identity : ∀ {ℓ} {X : System {ℓ}} → Span X X
identity {X = X} = IdImpl X
