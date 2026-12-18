{-
  Characterize comparisons by their action on the chosen representatives
  and lifts of morphisms.
-}
module Towers.TotalLocallyTotal.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory using (WildBicategory)
open import Towers.Implementation using (System)
open import Towers.TotalLocallyTotal.Base
open import Towers.Category using (PreservingTotalLocallyTotalBicategory)

module _ {ℓ} where
  open Presentation using (choice)

  module _ {X Y : System {ℓ}} (F G : Presented X Y) where
    private
      Cells = WildBicategory.hom PreservingTotalLocallyTotalBicategory
        X Y W.[ F , G ]
      Keeps = E.PreservesChoice (choice (F .snd)) (choice (G .snd))

    -- Changing the description of the state action leaves the span
    -- map and its proof of preservation of selected transitions intact.
    comparisons : Cells ≃
      (Σ[ p ∈ Σ _ Keeps ]
        L.preservesLifts (underlying F) (underlying G) (p .fst))
    comparisons = Σ-cong-equiv-fst
      {B = λ p → L.preservesLifts (underlying F) (underlying G) (p .fst)}
      (E.markedMapEquiv (choice (F .snd)) (choice (G .snd)))

    representatives : (u : Cells) → Keeps (u .fst .fst)
    representatives u = comparisons .fst u .fst .snd
