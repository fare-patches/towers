{-
  Two flags can be set independently and never cleared. The upper
  layer uses 10 in both directions. The lower layer uses 00 as its
  crossing point for observation and 11 as its crossing point for realization.
-}
module Towers.Counterexamples.Fixtures.TwoFlags where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Instances.BinProduct
import Cubical.Categories.Span.Base as S
open import Towers.Counterexamples.Fixtures.Events using (Silent)
open import Towers.Counterexamples.Fixtures.Return using (Bottom)
open import Towers.Experiments.Independent.Pair

open JourneyPair

M = Bottom ×C Bottom

mid : Category.ob M
mid = true , false

upper : JourneyPair Silent M
upper = aligned (S.span Silent (𝟙⟨ Silent ⟩) (Constant Silent M mid))

lower : JourneyPair M Silent
lower .observe =
  S.span Silent (𝟙⟨ Silent ⟩) (Constant Silent M (false , false))
lower .realize = S.span Silent (Constant Silent M (true , true)) (𝟙⟨ Silent ⟩)
