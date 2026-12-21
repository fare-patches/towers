{-
  Strong interpretability composes. At the interface we use the
  upper layer's slack tests. The stack keeps the lower layer's tests.

  A machine state determines a bytecode observation whenever one
  exists. Unique slack in the bytecode layer then determines how to
  reach a source observation. For realization we follow the same
  reasoning backwards through the slack. Faithful interpretability
  accounts for the transition between those two crossings.

  Aligned composition has no middle transition to choose. Skew
  composition needs uniqueness even when both inputs are aligned.
  UniqueExtensions isolates the minimum needed at the interface
  to recover the endpoint witnesses. UniqueSlack supplies it.
  We also test full embeddings of the concrete legs separately.
  Those concern changes between two witnesses of the same kind.
-}
module Towers.Skew.Interpretability.StrongComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (compEquiv; lCancelIsEquiv)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; cancel-isEmbedding)
open import Cubical.Data.Sigma
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Cubical.Categories.Instances.PathPullback using (module PathPullback)
open import Cubical.Categories.Span.Relation using (fullyFaithfulLeftCompose)
open import Towers.Interpretability using (FullEmbedding) renaming (strongInterpretabilityCompose to alignedCompose)
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Interpretability.Strong
open import Towers.Skew.Interpretability.UniqueSlack
open import Towers.Skew.Trips using (TransitionCorrespondence; compositeCorrespondence)
open import Towers.Skew.Interpretability using (FaithfulInterpretability)
open import Towers.Skew.Interpretability.Composition using (faithfulInterpretabilityCompose)

open Functor
open SkewImplementation

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Match realizations from U to L and observations from L to U.
  -- Neither match records an intervening middle transition.
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U

  embeddingsExact : BothLegsFullEmbeddings U → BothLegsFullEmbeddings L →
    BothLegsFullEmbeddings composeExact
  embeddingsExact (ur , uo) (lr , lo) =
    alignedCompose (realize U) (realize L) ur lr ,
    isEmbedding-∘ (lo .fst) (P.embedding₁ (uo .fst)) ,
    fullyFaithfulLeftCompose (observe L) (observe U) (lo .snd) (uo .snd)
    where module P = PathPullback (View.awayLeg (observe L)) (View.homeLeg (observe U))

private
  module _ {ℓ} {X Y Z : Computation {ℓ}} (F : Functor X Y) (G : Functor Y Z) where
    stack : FullEmbedding F → FullEmbedding G → FullEmbedding (G ∘F F)
    stack f g .fst = isEmbedding-∘ (g .fst) (f .fst)
    stack f g .snd x y =
      compEquiv (_ , f .snd x y) (_ , g .snd (F ⟅ x ⟆) (F ⟅ y ⟆)) .snd

    cancel : FullEmbedding G → FullEmbedding (G ∘F F) → FullEmbedding F
    cancel g gf .fst = cancel-isEmbedding (F .F-ob) (G .F-ob) (g .fst) (gf .fst)
    cancel g gf .snd x y = lCancelIsEquiv (G .F-hom) (F .F-hom)
      (gf .snd x y) (g .snd (F ⟅ x ⟆) (F ⟅ y ⟆))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private
    module B = Budgeted U L up down
    module Both = DirectionalSkewView B.composite
    module Lower = DirectionalSkewView L

    -- Realize from the top down. The lower witness comes second.
    lowerRealization : Functor Both.R Lower.R
    lowerRealization .F-ob (((_ , x) , _) , _) = x
    lowerRealization .F-hom ((_ , f) , _) = f
    lowerRealization .F-id = refl
    lowerRealization .F-seq _ _ = refl

    -- Observe from the bottom up. The lower witness comes first.
    lowerObservation : Functor Both.O Lower.O
    lowerObservation .F-ob (((x , _) , _) , _) = x
    lowerObservation .F-hom ((f , _) , _) = f
    lowerObservation .F-id = refl
    lowerObservation .F-seq _ _ = refl

  -- Only combinations actually admitted at this interface matter.
  -- We need no assumption about upper states the lower layer never sees.
  InterfaceEmbeddings : Type ℓ
  InterfaceEmbeddings = FullEmbedding lowerRealization × FullEmbedding lowerObservation

  embeddingsCompose : BothLegsFullEmbeddings L → InterfaceEmbeddings → BothLegsFullEmbeddings B.composite
  embeddingsCompose (r , o) (downOK , upOK) =
    stack lowerRealization Lower.R.concreteLeg downOK r ,
    stack lowerObservation Lower.O.concreteLeg upOK o

  interfaceEmbeddingsNecessary : BothLegsFullEmbeddings L → BothLegsFullEmbeddings B.composite → InterfaceEmbeddings
  interfaceEmbeddingsNecessary (r , o) (bothR , bothO) =
    cancel lowerRealization Lower.R.concreteLeg r bothR ,
    cancel lowerObservation Lower.O.concreteLeg o bothO

  -- Once the lower witness is known, is there at most one choice
  -- of slack, its budget evidence and the matching upper witness?
  UniqueExtensions : Type ℓ
  UniqueExtensions = isEmbedding (F-ob lowerRealization) × isEmbedding (F-ob lowerObservation)

  uniqueEndpointsCompose : UniqueEndpoints L → UniqueExtensions → UniqueEndpoints B.composite
  uniqueEndpointsCompose (r , o) (dr , uo) =
    isEmbedding-∘ r dr , isEmbedding-∘ o uo

  uniqueExtensionsNecessary : UniqueEndpoints L → UniqueEndpoints B.composite → UniqueExtensions
  uniqueExtensionsNecessary (r , o) (cr , co) =
    cancel-isEmbedding (F-ob lowerRealization) Lower.R.concreteState r cr ,
    cancel-isEmbedding (F-ob lowerObservation) Lower.O.concreteState o co

  strongInterpretabilityCompose : (outerUp outerDown : Test C)
    (hi : TransitionCorrespondence U) (lo : TransitionCorrespondence L) →
    StrongInterpretability U hi up down →
    StrongInterpretability L lo outerUp outerDown →
    StrongInterpretability B.composite (compositeCorrespondence U L up down hi lo)
      outerUp outerDown
  strongInterpretabilityCompose outerUp outerDown hi lo
    ((_ , middle) , upper) ((points , outer) , lower) =
    (uniqueEndpointsCompose points (uniqueSlack→extensions U L up down middle) ,
     uniqueSlackCompose U L up down outerUp outerDown middle outer) ,
    faithfulInterpretabilityCompose U L up down hi lo upper lower
