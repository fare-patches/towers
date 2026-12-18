{-
  These formulations follow the thesis diagrams where their hypotheses
  differ from the prose. Transition tests are explicit parameters.
-}
module Towers.Diagrams where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*; Unit*)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Completeness
open import Towers.Bounds.Base
open import Towers.Runs.Base

module _ {ℓ} where

  open import Cubical.Data.Sum using (inl)
  -- Literal versions of the diagrams with tests supplied separately.
  module Diagrams {A C : System {ℓ}} (I : Implementation A C) where
    open View I

    -- step-completeness asks for an A₁ step but permits any C effect.
    StepCompleteness : Test A → Type ℓ
    StepCompleteness atomic = Completeness I atomic (λ _ → Unit* {ℓ})

    Backward : Test A → Test C → Type ℓ
    Backward P Q = (z : O.ob) {x : Category.ob C}
      (f : C [ x , concrete z ]) → Q f →
      Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ y , z ] ] P (Functor.F-hom Φ g) ×
        (Σ[ p ∈ concrete y ≡ x ]
          PathP (λ i → C [ p i , concrete z ]) (effect g) f)

    -- bounded-strong-liveness tests the total effect of an arbitrary
    -- atomic segment, not necessarily the number of atomic steps.
    MeasuredStrong : Test A → Test C → Test C → Type ℓ
    MeasuredStrong P Q S = (x : O.ob) {n : ℕ} {y : Category.ob C}
      {f : C [ concrete x , y ]}
      (s : Count.Segment C S (concrete x) n f) → Q f →
      Runs.Hit I P x (Count.At C S (concrete x) s)

    measured→counted : (P : Test A) (Q S : Test C) (n : ℕ) →
      (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x n f → Q f) →
      MeasuredStrong P Q S → Bounds.BoundedStrong I P S n
    measured→counted P Q S n long hit x s = hit x s (long s)

  module DiagramIdentity (X : System {ℓ}) where
    open Diagrams (idImpl X)

    step : (P : Test X) → StepCompleteness P
    step P x h _ =
      _ , h , tt* , refl , refl

    backward : (P : Test X) → Backward P P
    backward P x f p = _ , f , p , refl , refl

    measured : (P S : Test X) → MeasuredStrong P P S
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

    backwardCompose : Upper.Backward P Q → Lower.Backward Q R →
      Composite.Backward P R
    backwardCompose hi lo ((x , y) , p) f rf with lo y f rf
    ... | v , g , qg , eq with along p (Functor.F-hom VL.Φ g) qg
      where
      Goal : (m : Category.ob M) → VU.concrete x ≡ m → Type ℓ
      Goal m r = (t : M [ VL.Φ ⟅ v ⟆ , m ]) → Q t →
        Σ[ u ∈ VU.O.ob ] Σ[ h ∈ VU.O.Hom[ u , x ] ]
          P (Functor.F-hom VU.Φ h) ×
          (Σ[ q ∈ VU.concrete u ≡ VL.Φ ⟅ v ⟆ ]
            PathP (λ i → M [ q i , r i ]) (VU.effect h) t)
      along : ∀ {m} (r : VU.concrete x ≡ m) → Goal m r
      along = J Goal (hi x)
    ... | u , h , ph , q , e = ((u , v) , q) , ((h , g) , e) , ph , eq

    -- Sufficient for the step diagram if the lower layer lifts all effects.
    stepCompose : Upper.StepCompleteness P → CompletenessForAllTransitions L →
      Composite.StepCompleteness P
    stepCompose = completeCompose U L {P} (λ _ s → s)
