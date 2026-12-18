{-
  Choose representatives for all states and lifts between all
  observable endpoints. These choices are independent. A comparison
  acts on state marks and preserves selected transitions.
-}
module Towers.TotalLocallyTotal.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Categories.Span.Marked as M
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
open import Towers.Implementation
open import Towers.Structural.Base using (SplitTotal; SplitLocallyTotal)

open M.Marked

module _ {ℓ} where
  private variable
    X Y : System {ℓ}

  record Presentation (X Y : System {ℓ}) (T : M.Marked X Y) : Type ℓ where
    no-eta-equality
    constructor presents
    field
      lifts : L.ChosenLifts (T .unmarked)
      choice : E.Choice T

  Presented : System {ℓ} → System {ℓ} → Type (ℓ-suc ℓ)
  Presented X Y = Σ (M.Marked X Y) (Presentation X Y)

  underlying : Presented X Y → L.SplitSpan X Y
  underlying (T , p) = T .unmarked , Presentation.lifts p

  present : (f : Implementation X Y) →
    SplitTotal f × SplitLocallyTotal f → Presented X Y
  present f (s , l) = M.graphMarked f s ,
    presents l (E.choice s (λ a → a , refl) (M.uniqueGraph f s))
