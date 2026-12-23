{-
  StrongStepLiveness composes when the two layers agree on
  what counts as an intermediate step. For ordinary Liveness
  of the straight composite, the lower layer may leave concrete
  slack if the upper layer guarantees StrongLiveness.

  Ordinary Liveness of both layers alone does not suffice.
  In Towers.Examples.Parity, layersLive and exactFails show
  that even a strongly live lower layer can skip every later
  safe point of the upper layer.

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
  stronglyLiveId : (P : Progress X ℓ) → StrongLiveness (idImpl X) P (isProgress P)
  -- Take the first progressing step.
  stronglyLiveId P x T i more with more (Category.id X) i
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
  stronglyLiveCompose : (R : Test C) →
    StrongLiveness U P (isProgress Q) → StrongLiveness L Q R →
    StrongLiveness (U I⋆ L) P R
  -- Take abstract and intermediate progress as the two step tests.
  stronglyLiveCompose = strongStepLivenessCompose U L (isProgress P) (isProgress Q)

  -- StrongLiveness above and ordinary Liveness below suffice for
  -- ordinary Liveness of the composite. Both layers must agree on
  -- the entire intermediate transition.
  -- See Towers.Examples.Parity.exactFails for failure without this match.
  liveCompose : (R : Progress C ℓ) →
    StrongLiveness U P (isProgress Q) → Liveness L Q R → Liveness (U I⋆ L) P R
  -- Allow concrete slack in the lower bridge during composition.
  liveCompose R hi lo ((u , x) , p) T root more =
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
  measuredStrongLiveId :
    (μ : ProgressMeasure C) (t : ℕ) (S : Test C) →
    MeasuredStrongLiveness (idImpl C) (moreThan μ t) μ t S
  -- The last boundary accounts for the entire measured run.
  measuredStrongLiveId μ t S x {f = f} s pf = _ , f , Count.last C S x s , lift pf

  -- The same amount of work suffices on both sides.
  boundedLiveId : (Q : Progress C ℓ) →
    BoundedLiveness (idImpl C) Q Q
  -- Use the entire run f with an empty suffix.
  boundedLiveId Q x f q = _ , f , Category.id C , sym (Category.⋆IdR C f) , q

  -- The identity is live for any shared notion of progress Q.
  liveId : (Q : Progress C ℓ) → Liveness (idImpl C) Q Q
  -- One progressing concrete step meets the identity bound.
  liveId Q = stepBound→live (idImpl C) Q Q (boundedLiveId Q)

  -- Every goal keeps its own bound.
  uniformLiveId : (Q : ℕ → Progress C ℓ) →
    UniformLiveness (idImpl C) Q Q
  -- Choose n itself and apply the identity bound for Q n.
  uniformLiveId Q n = n , boundedLiveId (Q n)
