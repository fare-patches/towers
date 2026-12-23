{-
  An earliest observation leaves every alternative observation
  available. For example, we may read a flag now and finish a
  pending store later. Finishing an irreversible store first
  could rule out reading the old value.

  The order is determined by runs. Sending a message twice may
  reach the same state as sending it once, yet fail to account
  for the original run. This distinction lets us recover an
  explanation of the very run we were given, and survives stacking.
-}
module Towers.Appendix.EarliestObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Span.Cospan using (module CospanMaps)
open import Towers.Bridge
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

  -- An earliest observer supplies an explanation of every concrete
  -- run between a given realization and a given observation.
  earliest→splitWeakInterpretability : {S : Test C} (obs : Observability I S) →
    ObservesEarliest S obs → SplitWeakInterpretability I
  -- Choose doing nothing at o. The two concrete suffixes cancel,
  -- so the composite bridge run g ⋆ j accounts for f alone.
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

  -- Stacking earliest observers preserves every alternative report,
  -- including those outside the budget used to choose the first.
  observesEarliestCompose : {S : Test C} (hi : Observability U up) (lo : Observability L S) →
    ObservesEarliest U up hi → ObservesEarliest L S lo →
    ObservesEarliest stack S (observabilityCompose {S} hi lo)
  -- Use the lower remainder jL to form the upper alternative.
  -- The resulting jU and jL agree by upperEq.
  observesEarliestCompose hi lo firstU firstL (rL , rU , ul , _) f (oL′ , oU′ , lu′ , _) k′ =
    let _ , ll′ , _ = lo rL f
        middle = ul ⋆ L.abstractTransition ll′
        _ , _ , lu , _ = hi rU middle
        jL , lowerEq = firstL rL f oL′ k′
        jU , upperEq = firstU rU middle oU′ (L.abstractTransition jL ⋆ lu′)
        cell = Iso.inv (conjointConjoint lu lu′ (U.concreteTransition jU)
          (L.abstractTransition jL)) upperEq
    in (((jU , jL) , cell .fst) , cell .snd) , lowerEq
