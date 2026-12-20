{-
  A safe point for observation need not be a safe point for
  realization. Can we get from one to the other within budget
  and resume at exactly the abstract state we just observed?
  The implementation gets to choose which representation to use.

  Suppose we can read a stack frame while some registers are
  spilled, but must reload them before continuing. Restoring them
  in place suffices. We need no way to move the frame to an
  arbitrary address chosen by the caller.

  Resumption tests the concrete work but requires no abstract
  explanation of it. Below we show how to resume by
  realizing the abstract identity, and how to request an abstract
  transition once we have resumed. Only then do we allow overshoot.
  See Towers.Examples.Resumption for the difference this makes.
-}
module Towers.Skew.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Realizability
open import Towers.Skew.Base
open import Towers.Skew.Excursion using (module Excursion; ExcursionThroughAbstract)
open import Towers.Structural using (SplitTotal)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- o tells us where we stopped and what we saw. Choose r with the
  -- same abstract state and give the concrete transition f to reach it.
  Resumption : Test C → Type ℓ
  Resumption small = (o : O.ob) →
    Σ[ r ∈ R.ob ] (R.abstractState r ≡ O.abstractState o) ×
      (Σ[ f ∈ C [ O.concreteState o , R.concreteState r ] ] small f)

  -- One sufficient condition. For each abstract state, total picks
  -- a realization r of that very state. Allowing an advance first
  -- could leave us past the state we wanted to resume at.
  --
  -- An excursion E through the abstract computation lets us specify
  -- both endpoints. Use o and the chosen r. The equality p lets us
  -- ask E to realize the identity between their abstract states.
  -- small requires the resulting concrete work to pass S for every
  -- matching pair, although we use it only for the chosen r.
  resumeByRealization : (E : ExcursionThroughAbstract I) (S : Test C) →
    SplitTotal (realize I) →
    (∀ o r (p : R.abstractState r ≡ O.abstractState o) →
      S (Excursion.takeHome E o r
        (subst (λ a → A [ O.abstractState o , a ]) (sym p) (Category.id A)))) →
    Resumption S
  resumeByRealization E S total small o with total (O.abstractState o)
  ... | r , p = r , p , _ , small o r p

  -- First take d from observation o to realization r within budget S.
  -- The equality p lets us ask for h starting at the meaning of r.
  -- Weak realizability supplies g ending at realization y. Its
  -- abstract transition is h to z followed by an unrestricted k
  -- from z to the state represented by y. Only d must pass S.
  resumeThenRealizeWeakly : {S : Test C} → Resumption S →
    WeakRealizability (realize I) → (o : O.ob) {z : Category.ob A} →
    (h : A [ O.abstractState o , z ]) →
    Σ[ r ∈ R.ob ] Σ[ p ∈ R.abstractState r ≡ O.abstractState o ]
    Σ[ d ∈ C [ O.concreteState o , R.concreteState r ] ] S d ×
    (Σ[ y ∈ R.ob ] Σ[ g ∈ R [ r , y ] ] Σ[ k ∈ A [ z , R.abstractState y ] ]
      R.abstractTransition g ≡
        (subst (λ a → A [ a , z ]) (sym p) h ⋆⟨ A ⟩ k))
  resumeThenRealizeWeakly resume weaklyRealizable o {z} h with resume o
  ... | r , p , d , sd = r , p , d , sd ,
    weaklyRealizable r (subst (λ a → A [ a , z ]) (sym p) h)

module _ {ℓ} {A C : Computation {ℓ}} where
  -- In an aligned implementation the same witness x serves both
  -- purposes. We can resume in place if S admits doing nothing.
  alignedResumption : (I : Implementation A C) (S : Test C) →
    (∀ {x} → S (Category.id C {x})) → Resumption (aligned I) S
  alignedResumption I S ids x = x , refl , Category.id C , ids
