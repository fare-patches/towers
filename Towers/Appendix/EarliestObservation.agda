{-
  Can we stop to observe a program without ruling out any observation
  we could have made by letting the machine run longer?

  Suppose we can read a flag now or finish a pending store first.
  Reading now is an earliest observation if we can still account for
  finishing the store afterwards. Finishing the store first would
  rule out reading the old value if the store is irreversible.

  We compare runs, including their effects. Reaching the same final
  state by sending a message twice would not explain a run that sent
  it once. Earliest refers to the order of execution, not elapsed time.
-}
module Towers.Appendix.EarliestObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open import Towers.Implementation
open import Towers.Test using (Test)
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)
open import Towers.Skew.Interpretability using (SplitWeakInterpretability)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  open Category C using (_⋆_)

  -- Every alternative advance k′ must factor through k. The bridge
  -- must account for the remaining work between the two observations.
  EarliestObservation : ∀ {z} (o : O.ob) → C [ z , O.concreteState o ] → Type ℓ
  EarliestObservation {z} o k =
    (o′ : O.ob) (k′ : C [ z , O.concreteState o′ ]) →
    Σ[ j ∈ B [ observeAt o , observeAt o′ ] ] k ⋆ concreteTransition j ≡ k′

  -- S bounds the advance we choose. We compare it with every possible
  -- advance, even one outside S. Several choices may qualify as earliest.
  ObservesEarliest : (S : Test C) → Observability I S → Type ℓ
  ObservesEarliest S obs = (r : R.ob) {z : Category.ob C} (f : C [ R.concreteState r , z ]) →
    let o , _ , k , _ = obs r f in EarliestObservation o k

  -- If f already ends at the requested observation point, doing nothing
  -- is an alternative. Factor that identity through the chosen advance
  -- and append the remaining bridge run to obtain a lift of f itself.
  earliest→splitWeakInterpretability : {S : Test C} (obs : Observability I S) →
    ObservesEarliest S obs → SplitWeakInterpretability I
  earliest→splitWeakInterpretability obs first r o f =
    let _ , g , k , _ , eq = obs r f
        j , idle = first r f o (Category.id C)
    in g B.⋆ j , Functor.F-seq concreteLeg g j
       ∙ cong (_⋆ concreteTransition j) eq
       ∙ Category.⋆Assoc C f k _ ∙ cong (f ⋆_) idle ∙ Category.⋆IdR C f

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  open Stack U L up down
  open CospanMaps M using (conjointConjoint)
  private
    module L = SkewImplementation L
    module U = SkewImplementation U
    open Category M using (_⋆_)

  -- Factor the alternative machine run below. Its remaining middle
  -- work, followed by the alternative observation slack, gives the
  -- run to factor above. The upper equality joins the two bridge runs.
  observesEarliestCompose : {S : Test C} (hi : Observability U up) (lo : Observability L S) →
    ObservesEarliest U up hi → ObservesEarliest L S lo →
    ObservesEarliest stack S (observabilityCompose {S} hi lo)
  observesEarliestCompose hi lo firstU firstL (rL , rU , ul , _) f (oL′ , oU′ , lu′ , _) k′ =
    let _ , ll′ , _ = lo rL f
        middle = ul ⋆ L.abstractTransition ll′
        _ , _ , lu , _ = hi rU middle
        jL , lowerEq = firstL rL f oL′ k′
        jU , upperEq = firstU rU middle oU′ (L.abstractTransition jL ⋆ lu′)
        cell = Iso.inv (conjointConjoint lu lu′ (U.concreteTransition jU)
          (L.abstractTransition jL)) upperEq
    in (((jU , jL) , cell .fst) , cell .snd) , lowerEq
