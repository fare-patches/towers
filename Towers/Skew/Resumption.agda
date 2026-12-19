{-
  Resuming a particular observation calls for one compatible realization.
  The concrete execution moves forward from the observed state to the
  selected representative. A counit would go in the opposite direction
  and would have to work for every matching representative.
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

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  Resumption : Test C → Type ℓ
  Resumption small = (o : O.O.ob) →
    Σ[ r ∈ R.O.ob ] (R.φ ⟅ r ⟆ ≡ O.concrete o) ×
      (Σ[ f ∈ C [ O.φ ⟅ o ⟆ , R.concrete r ] ] small f)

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
