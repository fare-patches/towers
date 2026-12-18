{-
  Local totality chooses lifts along the abstract leg. Comparisons
  preserve these choices exactly as in the library of split spans.
-}
module Towers.Split where

open import Cubical.Categories.Span.Split using (SplitSpans)
open import Cubical.WildCat.Bicategory.Homotopy using (homotopyCategory)

module _ {ℓ} where
  LocallyTotalBicategory = SplitSpans {ℓ} {ℓ}
  LocallyTotalCategory = homotopyCategory LocallyTotalBicategory
