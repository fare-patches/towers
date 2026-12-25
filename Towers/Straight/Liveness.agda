{-
  Two live layers can have a straight composite that makes no
  abstract progress. In Towers.Examples.Liveness.Parity, the lower layer
  skips every later safe point of the upper layer.

  If the upper layer can account for abstract progress at an
  intermediate step boundary (StrongLiveness), the lower layer
  can run past it and leave the extra work as concrete slack.
  When both layers agree on what counts as an intermediate step,
  StrongStepLiveness itself composes.

  Towers.Skew.Liveness shows how skew composition accommodates
  the intervening work as slack.
-}
module Towers.Straight.Liveness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Straight.Base
open import Cubical.Data.Nat using (ℕ)
open import Towers.Test using (Test)
open import Towers.Liveness public
open import Towers.Liveness.Composition using (withSlack; afterAdvance; composeAt)
open ProgressMeasure using (moreThan)

module _ {ℓ} {A C : Computation {ℓ}} (I : StraightImplementation A C) where
  -- Every bridge state is a possible departure in a straight implementation.
  open FromPoints I (λ x → x) public

open Progress using (isProgress)

module _ {ℓ} (X : Computation {ℓ}) where
  -- The identity preserves progress at concrete step boundaries.
  strongLivenessId : (P : Progress X ℓ) → StrongLiveness (idImpl X) P (isProgress P)
  -- Take the first progressing step.
  strongLivenessId P x T i more with more (Category.id X) i
  ... | y , g , pg , tg = y , g , subst T (Category.⋆IdL X g) tg , pg

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
         (L : StraightImplementation M C)
         (P : Test A) (Q : Test M) (R : Test C) where
  -- Every infinite run of R-steps eventually accomplishes P when both layers
  -- agree on the intermediate step Q.
  strongStepLivenessCompose :
    StrongStepLiveness U P Q → StrongStepLiveness L Q R →
    StrongStepLiveness (U I⋆ L) P R
  -- A straight lower layer can start at any bridge state.
  strongStepLivenessCompose hi lo ((u , x) , p) = composeAt U L P Q R u x p (hi u) (λ y _ → lo y)

module _ {ℓ} {A M C : Computation {ℓ}} (U : StraightImplementation A M)
         (L : StraightImplementation M C)
         (P : Progress A ℓ) (Q : Progress M ℓ) where
  -- StrongLiveness composes when the upper layer accepts every
  -- progressing intermediate transition as a step.
  strongLivenessCompose : (R : Test C) →
    StrongLiveness U P (isProgress Q) → StrongLiveness L Q R →
    StrongLiveness (U I⋆ L) P R
  -- Take abstract and intermediate progress as the two step tests.
  strongLivenessCompose = strongStepLivenessCompose U L (isProgress P) (isProgress Q)

  -- StrongLiveness above and ordinary Liveness below suffice for
  -- ordinary Liveness of the composite. Both layers must agree on
  -- the entire intermediate transition.
  -- See Towers.Examples.Liveness.Parity.exactFails for failure without this match.
  livenessCompose : (R : Progress C ℓ) →
    StrongLiveness U P (isProgress Q) → Liveness L Q R → Liveness (U I⋆ L) P R
  -- Allow concrete slack in the lower bridge during composition.
  livenessCompose R hi lo ((u , x) , p) T root more =
    finish (composeAt U (withSlack L) (isProgress P) (isProgress Q) (isProgress R)
      u ((x , Bridge.concreteState L x) , Category.id C) p (hi u)
      (λ { ((y , c) , d) _ → afterAdvance L (λ z → z) Q R lo y c d }) T root more)
    where
    -- An accomplishment with slack in the lower bridge gives an
    -- accomplishment on a prefix of the original concrete execution.
    finish : Accomplishment (U I⋆ withSlack L) (isProgress P)
      ((u , ((x , Bridge.concreteState L x) , Category.id C)) , p) T →
      Accomplishment (U I⋆ L) (isProgress P) ((u , x) , p) (PrefixOf C _ T)
    -- The lower run starts with no advance. Its final slack s is
    -- exactly the suffix left over after the composite bridge run.
    finish (((w , ((z , b) , s)) , path) , ((h , ((g , f) , low)) , match) , tf , ph) =
      ((w , z) , path) , ((h , g) , match) , (b , f , s , tf , sym (Category.⋆IdL C f) ∙ low) , ph

module _ {ℓ} (C : Computation {ℓ}) where
  -- For the identity, the same measurement threshold suffices on both sides.
  measuredStrongLivenessId :
    (μ : ProgressMeasure C) (t : ℕ) (S : Test C) →
    MeasuredStrongLiveness (idImpl C) (moreThan μ t) μ t S
  -- The last boundary accounts for the entire measured run.
  measuredStrongLivenessId μ t S x {f = f} s pf = _ , f , Count.last C S x s , lift pf

  -- The same amount of work suffices on both sides.
  boundedLivenessId : (Q : Progress C ℓ) →
    BoundedLiveness (idImpl C) Q Q
  -- Use the entire run f with an empty suffix.
  boundedLivenessId Q x f q = _ , f , Category.id C , sym (Category.⋆IdR C f) , q

  -- The identity is live for any shared notion of progress Q.
  livenessId : (Q : Progress C ℓ) → Liveness (idImpl C) Q Q
  -- One progressing concrete step meets the identity bound.
  livenessId Q = boundedLiveness→liveness (idImpl C) Q Q (boundedLivenessId Q)

  -- Every goal keeps its own bound.
  uniformLivenessId : (Q : ℕ → Progress C ℓ) →
    UniformLiveness (idImpl C) Q Q
  -- Choose n itself and apply the identity bound for Q n.
  uniformLivenessId Q n = n , boundedLivenessId (Q n)
