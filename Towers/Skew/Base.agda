{-
  The two directions can have different witnesses and different
  transition categories. Neither direction has to be total.
-}
module Towers.Skew.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation

record SkewImplementation {ℓ} (A C : Computation {ℓ}) : Type (ℓ-suc ℓ) where
  no-eta-equality
  field
    realize : Implementation A C
    observe : Implementation C A

open SkewImplementation

-- An aligned implementation shares one apex in both directions.
module _ {ℓ} {A C : Computation {ℓ}} where
  aligned : Implementation A C → SkewImplementation A C
  aligned I .realize = I
  aligned I .observe = converseSpan I

  realizeAligned : (I : Implementation A C) → realize (aligned I) ≡ I
  realizeAligned I = refl

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Both directions require an exact match in the middle.
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U
