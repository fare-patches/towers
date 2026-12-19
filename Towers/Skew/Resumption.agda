{-
  Resuming a particular observation calls for one compatible realization.
  The concrete transition moves forward from the observed state to the
  selected representative. The ordinary span counit in Skew.Adjunction
  identifies all matching representatives.
  TransitionRealization allows the caller to specify the destination.
-}
module Towers.Skew.Resumption where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness
open import Towers.Skew.Base
open import Towers.Skew.Realization using (TransitionRealization)
open import Towers.Structural using (SplitTotal)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  Resumption : Test C → Type ℓ
  Resumption small = (o : O.O.ob) →
    Σ[ r ∈ R.O.ob ] (R.φ ⟅ r ⟆ ≡ O.concrete o) ×
      (Σ[ f ∈ C [ O.φ ⟅ o ⟆ , R.concrete r ] ] small f)

  -- A realization prefix can change the abstract state. To resume
  -- at the exact meaning we ask for a representative of that state.
  resumeByRealization : (E : TransitionRealization I) (S : Test C) →
    SplitTotal (realize I) →
    (∀ o r (p : R.φ ⟅ r ⟆ ≡ O.concrete o) →
      S (TransitionRealization.realizeTransition E o r
        (subst (λ a → A [ O.concrete o , a ]) (sym p) (Category.id A)))) →
    Resumption S
  resumeByRealization E S total small o with total (O.concrete o)
  ... | r , p = r , p , _ , small o r p

  -- Observation supplies o. Resumption reaches a realization of
  -- exactly its meaning. Only then may prefix completeness overshoot
  -- the next request. The path p transports a request across equality.
  resumePrefix : {S : Test C} → Resumption S →
    PrefixCompleteness (realize I) → (o : O.O.ob) {z : Category.ob A} →
    (h : A [ O.concrete o , z ]) →
    Σ[ r ∈ R.O.ob ] Σ[ p ∈ R.φ ⟅ r ⟆ ≡ O.concrete o ]
    Σ[ d ∈ C [ O.φ ⟅ o ⟆ , R.concrete r ] ] S d ×
    (Σ[ y ∈ R.O.ob ] Σ[ g ∈ R.O [ r , y ] ] Σ[ k ∈ A [ z , R.φ ⟅ y ⟆ ] ]
      Functor.F-hom R.φ g ≡
        (subst (λ a → A [ a , z ]) (sym p) h ⋆⟨ A ⟩ k))
  resumePrefix resume complete o {z} h with resume o
  ... | r , p , d , sd = r , p , d , sd ,
    complete r (subst (λ a → A [ a , z ]) (sym p) h)

module _ {ℓ} {A C : Computation {ℓ}} where
  alignedResumption : (I : Implementation A C) (S : Test C) →
    (∀ {x} → S (Category.id C {x})) → Resumption (aligned I) S
  alignedResumption I S ids x = x , refl , Category.id C , ids

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- First resume below. From that particular representative, lift the
  -- middle transition required to resume above. The resulting concrete
  -- budget may be larger than either input budget.
  resumeCompose : {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    Completeness (realize L) middle second →
    Resumption U middle → Resumption L first →
    Resumption (composeExact U L) combined
  resumeCompose {middle} {second = second} combine liftMiddle hi lo
    ((v , u) , p) with hi u | lo v
  ... | r , e , d , sd | s , q , g , sg
    with liftAlong (realize L) {middle} {second} liftMiddle s (q ∙ p) d sd
  ... | w , k , sk , match , _ =
    ((r , w) , sym match) , e , (g ⋆⟨ C ⟩ View.effect (realize L) k) ,
    combine g _ sg sk
