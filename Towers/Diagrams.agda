module Towers.Diagrams where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing

open import Towers.Lifting
open import Towers.Laws using (identity)
open import Towers.Spans
open import Towers.Bounds
open import Towers.Runs

module _ {ℓ} where

 open import Cubical.Data.Sum using (inl)
 -- Literal versions of the diagrams with tests supplied separately.
 module Diagrams {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I hiding (Forward)

  -- The prefix completeness diagram permits any suffix. The prose
  -- also considers the restriction to simple suffixes.
  PrefixComplete = Lifting.IsPrefixComplete I (λ _ → Unit*)

  forget-overshoot : (P : Test A) →
    Lifting.IsPrefixComplete I P → PrefixComplete
  forget-overshoot P pc x h with pc x h
  ... | y , g , v , _ , p = y , g , v , tt* , p

  -- step-completeness asks for an A₁ step but permits any C effect.
  IsStepComplete : Test A → Type ℓ
  IsStepComplete atomic = IsComplete atomic (λ _ → Unit* {ℓ})

  -- stuttering-preserves-observability and its reverse variant.
  Forward = View.Forward I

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
  self = identity {X = X}
  open Diagrams self

  prefix-complete : PrefixComplete
  prefix-complete x h =
    _ , h , Category.id X , tt* , sym (Category.⋆IdR X h)

  step : (P : Test X) → IsStepComplete P
  step P x h _ =
    _ , h , tt* , refl , refl

  forward : (P : Test X) → Forward P P
  forward P x f p = _ , f , p , refl , refl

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

 module DiagramComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C)
   (P : Test A) (Q : Test M) (R : Test C) where
  module H = Diagrams U
  module B = Diagrams L
  module D = Diagrams (U I⋆ L)
  module Low = View L

  module High = View U

  forward-compose : H.Forward P Q → B.Forward Q R → D.Forward P R
  forward-compose hi lo ((x , y) , p) f rf with lo y f rf
  ... | v , g , qg , eq with liftAlong High.j High.Φ {Q} {P} hi x p
    (Functor.F-hom Low.Φ g) qg
  ... | u , h , ph , q , e = ((u , v) , q) , ((h , g) , e) , ph , eq

  backward-compose : H.Backward P Q → B.Backward Q R → D.Backward P R
  backward-compose hi lo ((x , y) , p) f rf with lo y f rf
  ... | v , g , qg , eq with along p (Functor.F-hom Low.Φ g) qg
    where
    Goal : (m : Category.ob M) → High.concrete x ≡ m → Type ℓ
    Goal m r = (t : M [ Low.Φ ⟅ v ⟆ , m ]) → Q t →
      Σ[ u ∈ High.O.ob ] Σ[ h ∈ High.O.Hom[ u , x ] ]
        P (Functor.F-hom High.Φ h) ×
        (Σ[ q ∈ High.concrete u ≡ Low.Φ ⟅ v ⟆ ]
          PathP (λ i → M [ q i , r i ]) (High.effect h) t)
    along : ∀ {m} (r : High.concrete x ≡ m) → Goal m r
    along = J Goal (hi x)
  ... | u , h , ph , q , e = ((u , v) , q) , ((h , g) , e) , ph , eq

  -- Sufficient for the step diagram if the lower layer lifts all effects.
  step-compose : H.IsStepComplete P → Properties.IsCompleteForAllTransitions L →
    D.IsStepComplete P
  step-compose = Composition.complete-compose U L {P} (λ _ s → s)

 module PrefixDiagramComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C) where
  -- For unconstrained overshoot the only remaining requirement is
  -- that upper observations extend along possible middle overshoots.
  prefix-compose : Diagrams.Forward U (λ _ → Unit*) (λ _ → Unit*) →
    Diagrams.PrefixComplete U → Diagrams.PrefixComplete L →
    Diagrams.PrefixComplete (U I⋆ L)
  prefix-compose extend =
    LiftingComposition.prefix-compose U L (λ _ → Unit*) (λ _ → Unit*) extend
      (λ _ _ _ _ → tt*)
