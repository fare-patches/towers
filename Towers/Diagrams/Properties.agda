{-
  These formulations follow the thesis diagrams where their hypotheses
  differ from the prose. Transition tests are explicit parameters.
-}
module Towers.Diagrams.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*; Unit*)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Progress.Base using (Progress)
open import Towers.Completeness
open import Towers.Liveness.Bounds.Base
open import Towers.Liveness.Base

open import Towers.Diagrams.Base

module _ {ℓ} where

  open import Cubical.Data.Sum using (inl)
  module _ {A C : System {ℓ}} (I : Implementation A C) where
    open Diagrams I
    measured→counted : (P : Progress A ℓ) (Q S : Progress C ℓ) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x (suc n) f →
        Progress.isProgress Q f) →
      MeasuredStrongLiveness P Q S → BoundedStrongLiveness I P S n
    measured→counted P Q S n long hit x s = hit x s (long s)

  module DiagramIdentity (X : System {ℓ}) where
    open Diagrams (idImpl X)

    step : (P : Test X) → StepCompleteness P
    step P x h _ =
      _ , h , tt* , refl , refl

    backward : (P : Test X) → BackwardLifting P P
    backward P x f p = _ , f , p , refl , refl

    measured : (P S : Progress X ℓ) → MeasuredStrongLiveness P P S
    measured P S x {f = f} s pf = _ , f , last s , pf
      where
      last : ∀ {n y} {u : X [ x , y ]}
        (t : Count.Segment X S x n u) →
        Count.At X S x t u
      last Count.start = refl
      last (Count.next _ _ _) = Cubical.Data.Sum.inl refl

  module DiagramComposition {A M C : System {ℓ}}
    (U : Implementation A M) (L : Implementation M C)
    (P : Test A) (Q : Test M) (R : Test C) where
    module Upper = Diagrams U
    module Lower = Diagrams L
    module Composite = Diagrams (U I⋆ L)
    module VU = View U
    module VL = View L

    backwardCompose : Upper.BackwardLifting P Q → Lower.BackwardLifting Q R →
      Composite.BackwardLifting P R
    backwardCompose hi lo ((x , y) , p) f rf with lo y f rf
    ... | v , g , qg , eq with along p (Functor.F-hom VL.φ g) qg
      where
      Goal : (m : Category.ob M) → VU.concrete x ≡ m → Type ℓ
      Goal m r = (t : M [ VL.φ ⟅ v ⟆ , m ]) → Q t →
        Σ[ u ∈ VU.O.ob ] Σ[ h ∈ VU.O.Hom[ u , x ] ]
          P (Functor.F-hom VU.φ h) ×
          (Σ[ q ∈ VU.concrete u ≡ VL.φ ⟅ v ⟆ ]
            PathP (λ i → M [ q i , r i ]) (VU.effect h) t)
      along : ∀ {m} (r : VU.concrete x ≡ m) → Goal m r
      along = J Goal (hi x)
    ... | u , h , ph , q , e = ((u , v) , q) , ((h , g) , e) , ph , eq

    -- Sufficient for the step diagram if the lower layer lifts all effects.
    stepCompose : Upper.StepCompleteness P → CompletenessForAllTransitions L →
      Composite.StepCompleteness P
    stepCompose = completeCompose U L {P} (λ _ s → s)
