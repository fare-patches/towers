{-
  Can we resume the concrete computation at exactly the abstract
  state we just observed? We need one representation we can reach within
  budget. Once there, we may ask for an abstract transition and, with
  weak realizability, allow the implementation to go beyond its end.

  A debugger may restore spilled registers in the current stack frame
  without being able to move that frame to an arbitrary address.
  Restoring the registers may take work even when the program has
  taken no further abstract step.

  An excursion through the abstract computation lets the caller
  specify the destination. Resumption lets the implementation choose.
  For an aligned implementation the observed state itself suffices
  whenever the budget admits doing nothing.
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
  private
    module R = View (realize I)
    module O = View (observe I)

  -- o tells us where we stopped and what we saw. Choose r with the
  -- same abstract state and give the concrete transition f to reach it.
  -- O.concrete names the right leg of observe, which here lands in A.
  Resumption : Test C → Type ℓ
  Resumption small = (o : O.O.ob) →
    Σ[ r ∈ R.O.ob ] (R.φ ⟅ r ⟆ ≡ O.concrete o) ×
      (Σ[ f ∈ C [ O.φ ⟅ o ⟆ , R.concrete r ] ] small f)

  -- A realization prefix can change the abstract state. To resume
  -- at the exact meaning we ask for a representative of that state.
  -- total picks r. The path p identifies its meaning with the one
  -- observed. E takes the abstract identity home, and small guarantees
  -- that the resulting concrete work passes S.
  resumeByRealization : (E : ExcursionThroughAbstract I) (S : Test C) →
    SplitTotal (realize I) →
    (∀ o r (p : R.φ ⟅ r ⟆ ≡ O.concrete o) →
      S (Excursion.takeHome E o r
        (subst (λ a → A [ O.concrete o , a ]) (sym p) (Category.id A)))) →
    Resumption S
  resumeByRealization E S total small o with total (O.concrete o)
  ... | r , p = r , p , _ , small o r p

  -- First take d from observation o to realization r within budget S.
  -- The equality p lets us ask for h starting at the meaning of r.
  -- Weak realizability then supplies g, which implements h followed
  -- by a further abstract transition k.
  resumePrefix : {S : Test C} → Resumption S →
    WeakRealizability (realize I) → (o : O.O.ob) {z : Category.ob A} →
    (h : A [ O.concrete o , z ]) →
    Σ[ r ∈ R.O.ob ] Σ[ p ∈ R.φ ⟅ r ⟆ ≡ O.concrete o ]
    Σ[ d ∈ C [ O.φ ⟅ o ⟆ , R.concrete r ] ] S d ×
    (Σ[ y ∈ R.O.ob ] Σ[ g ∈ R.O [ r , y ] ] Σ[ k ∈ A [ z , R.φ ⟅ y ⟆ ] ]
      Functor.F-hom R.φ g ≡
        (subst (λ a → A [ a , z ]) (sym p) h ⋆⟨ A ⟩ k))
  resumePrefix resume weaklyRealizable o {z} h with resume o
  ... | r , p , d , sd = r , p , d , sd ,
    weaklyRealizable r (subst (λ a → A [ a , z ]) (sym p) h)

module _ {ℓ} {A C : Computation {ℓ}} where
  alignedResumption : (I : Implementation A C) (S : Test C) →
    (∀ {x} → S (Category.id C {x})) → Resumption (aligned I) S
  alignedResumption I S ids x = x , refl , Category.id C , ids
