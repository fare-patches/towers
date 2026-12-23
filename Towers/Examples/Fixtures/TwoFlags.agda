{-
  Two flags can be set independently and never cleared. The upper
  layer uses 10 in both directions. The lower layer uses 00 as its
  crossing point for observation and 11 as its crossing point for realization.
-}
module Towers.Examples.Fixtures.TwoFlags where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Instances.BinProduct
import Cubical.Categories.Span.Base as S
open import Towers.Examples.Fixtures.Events using (Silent)
open import Towers.Examples.Fixtures.Return using (Bottom)

open import Cubical.Data.Unit using (Unit; tt)
open import Towers.Skew.Base
open import Towers.Straight.AsSkew using (fromStraight)
open SkewImplementation

M = Bottom ×C Bottom

-- The upper layer sees only the state with the first bit set.
mid : Category.ob M
mid = true , false

-- Both directions use that same intermediate state.
upper : SkewImplementation Silent M
upper = fromStraight (S.span Silent (𝟙⟨ Silent ⟩) (Constant Silent M mid))

-- Observe at 00 and realize at 11. Neither agrees with 10.
lower : SkewImplementation M Silent
-- Both projections into Silent are constant. The bridge still
-- remembers which changes to the intermediate flags are possible.
lower .bridgeSpan = S.span M (𝟙⟨ M ⟩) (Constant M Silent tt)
lower .RealizationPoint = Unit
lower .ObservationPoint = Unit
lower .realizeAt _ = true , true
lower .observeAt _ = false , false
