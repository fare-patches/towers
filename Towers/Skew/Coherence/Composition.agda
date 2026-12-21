{-
  Stack two coherent layers by pairing their histories and keeping
  the middle slack at each safe point. Require the two accounts of
  each interval to agree as in Stitching. This works for any two
  slack tests and again yields a coherent layer, ready to stack.

  A machine can report bytecode just before a store, while the
  source can observe only after it. The observation stores that step.
  A subsequent realization can require a load. The mixed transition
  accounts for both instructions, even if neither needs to execute
  on the machine.

  We reuse the safe points of budgeted comma composition. The two
  comparisons below identify its ordinary transitions with ours.
  At an observation the comma lists the lower layer first, so we
  exchange the entries. No transition is reversed.
-}
module Towers.Skew.Coherence.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (Span)
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.TotalCategory.Base
import Cubical.Categories.Instances.TotalCategory.Properties as TC
open import Cubical.Categories.Displayed.Instances.Reindex.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Towers.Implementation
open import Towers.Test using (Test)
import Towers.Skew.Pair as Pair
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Base hiding (crossings; correspondence; reverseCorrespondence)
open import Towers.Skew.Coherence.Stitching

module Stack {ℓ} {A M C : Computation {ℓ}}
             (U : SkewImplementation A M) (L : SkewImplementation M C)
             (toObservation toRealization : Test M) where
  module U = SkewImplementation U
  module L = SkewImplementation L
  module B = Budgeted U.crossings L.crossings toObservation toRealization
  module Old = Pair.DirectionalSkewView B.composite

  private
    open Middle M
    -- Project each pair of transitions into M before testing Fits.
    matching = reindex (StructureOver→Catᴰ comparisons)
      (U.concreteLeg ×F L.abstractLeg)
    layers = TC.Fst {Cᴰ = matching}

  open SkewImplementation
  open Span
  stack : SkewImplementation A C
  stack .history .apex = ∫C matching
  stack .history .left = U.abstractLeg ∘F (Fst U.W L.W ∘F layers)
  stack .history .right = L.concreteLeg ∘F (Snd U.W L.W ∘F layers)
  stack .Point realization = Old.R.ob
  stack .Point observation = Old.O.ob
  stack .atPoint realization (((r , s) , d) , _) =
    (U.atPoint realization r , L.atPoint realization s) , down d
  stack .atPoint observation (((v , o) , u) , _) =
    (U.atPoint observation o , L.atPoint observation v) , up u

  module New = Pair.DirectionalSkewView (crossings stack)
  realizationTransitions : ∀ x y → Iso (Old.R [ x , y ]) (New.R [ x , y ])
  realizationTransitions x y = idIso

  observationTransitions : ∀ x y → Iso (Old.O [ x , y ]) (New.O [ x , y ])
  observationTransitions x y .Iso.fun ((l , h) , square) = (h , l) , square
  observationTransitions x y .Iso.inv ((h , l) , square) = (l , h) , square
  observationTransitions x y .Iso.sec _ = refl
  observationTransitions x y .Iso.ret _ = refl

open import Cubical.Data.Unit using (Unit*)

-- Allow any middle transition when no slack policy is specified.
composeSkew : ∀ {ℓ} {A M C : Computation {ℓ}} →
  SkewImplementation A M → SkewImplementation M C → SkewImplementation A C
composeSkew U L = Stack.stack U L (λ _ → Unit*) (λ _ → Unit*)
