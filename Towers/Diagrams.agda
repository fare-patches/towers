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
open import Towers.Laws
open import Towers.Bounds
open import Towers.Runs

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 open import Cubical.Data.Sum using (inl)
 -- Literal versions of the diagrams with tests supplied separately.
 module Diagrams {A C : Category ℓ ℓ} (I : Implementation A C) where
  open Implementation _ _ I

  -- The prefix completeness diagram permits any suffix. The prose
  -- also considers the restriction to simple suffixes.
  PrefixComplete = Lifting.IsPrefixComplete (anySteps I)

  forget-overshoot : Lifting.IsPrefixComplete I → PrefixComplete
  forget-overshoot pc x h with pc x h
  ... | y , g , v , _ , p = y , g , v , tt* , p

  -- step-completeness asks for an A₁ step but permits any C effect.
  IsStepComplete : Test A → Type ℓ
  IsStepComplete atomic = Properties.LiftsProgress I atomic (λ _ → Unit*)

  -- stuttering-preserves-observability and its reverse variant.
  Forward : Test A → Test C → Type ℓ
  Forward P Q = (x : O.ob) {z : Category.ob C} (f : C [ x .fst , z ]) → Q f →
    Σ[ oz ∈ isObservable z ] P (Functor.F-hom Φ {x} {z , oz} f)

  Backward : Test A → Test C → Type ℓ
  Backward P Q = (z : O.ob) {x : Category.ob C} (f : C [ x , z .fst ]) → Q f →
    Σ[ ox ∈ isObservable x ] P (Functor.F-hom Φ {x , ox} {z} f)

  -- bounded-strong-liveness tests the total effect of an arbitrary
  -- atomic segment, not necessarily the number of atomic steps.
  MeasuredStrong : Test A → Test C → Test C → Type ℓ
  MeasuredStrong P Q S = (x : O.ob) {n : ℕ} {y : Category.ob C}
    {f : C [ x .fst , y ]}
    (s : Count.Segment C S (x .fst) n f) → Q f →
    Runs.Hit I P x (Count.At C S (x .fst) s)

  measured→counted : (P : Test A) (Q S : Test C) (n : ℕ) →
    (∀ {x y} {f : C [ x , y ]} → Count.Segment C S x n f → Q f) →
    MeasuredStrong P Q S → Bounds.BoundedStrong I P S n
  measured→counted P Q S n long hit x s = hit x s (long s)

 module DiagramIdentity (X : System {ℓ}) where
  open System X
  self = realize (identity {X = X})
  open Diagrams self

  prefix-complete : PrefixComplete
  prefix-complete x h =
    (_ , tt*) , h , Category.id cat , tt* , sym (Category.⋆IdR cat h)

  step : (P : Test cat) → IsStepComplete P
  step P x h _ = (_ , tt*) , h , tt* , refl , refl

  forward : (P : Test cat) → Forward P P
  forward P x f p = tt* , p

  backward : (P : Test cat) → Backward P P
  backward P x f p = tt* , p

  measured : (P S : Test cat) → MeasuredStrong P P S
  measured P S x {f = f} s pf = (_ , tt*) , f , last s , pf
    where
    last : ∀ {n y} {u : cat [ x .fst , y ]}
      (t : Count.Segment cat S (x .fst) n u) →
      Count.At cat S (x .fst) t u
    last Count.start = refl
    last (Count.next _ _ _) = Cubical.Data.Sum.inl refl

 module DiagramComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C)
   (P : Test A) (Q : Test M) (R : Test C) where
  module H = Diagrams U
  module B = Diagrams L
  module D = Diagrams (U I⋆ L)
  module Low = Implementation _ _ L

  forward-compose : H.Forward P Q → B.Forward Q R → D.Forward P R
  forward-compose hi lo (x , lx , ux) {z} f rf with lo (x , lx) f rf
  ... | lz , qf with hi (_ , ux) (Functor.F-hom Low.Φ {x , lx} {z , lz} f) qf
  ... | uz , pf = (lz , uz) , pf

  backward-compose : H.Backward P Q → B.Backward Q R → D.Backward P R
  backward-compose hi lo (z , lz , uz) {x} f rf with lo (z , lz) f rf
  ... | lx , qf with hi (_ , uz) (Functor.F-hom Low.Φ {x , lx} {z , lz} f) qf
  ... | ux , pf = (lx , ux) , pf

  -- Sufficient for the step diagram if the lower layer lifts all effects.
  step-compose : H.IsStepComplete P → Properties.IsCompleteForAllTransitions L →
    D.IsStepComplete P
  step-compose hi lo =
    Compose.lifts-compose U L P (λ _ → Unit*) (λ _ → Unit*) hi
    (λ x h sh → Impl.Implementation.IsComplete.proof lo {o = x} h sh)


 module PrefixDiagramComposition {A M C : Category ℓ ℓ}
   (U : Implementation A M) (L : Implementation M C) where
  -- For unconstrained overshoot the only remaining requirement is
  -- that upper observations extend along possible middle overshoots.
  prefix-compose : Diagrams.Forward U (λ _ → Unit*) (λ _ → Unit*) →
    Diagrams.PrefixComplete U → Diagrams.PrefixComplete L →
    Diagrams.PrefixComplete (U I⋆ L)
  prefix-compose extend =
    LiftingComposition.prefix-compose (anySteps U) (anySteps L) extend
      (λ _ _ _ _ → tt*)
