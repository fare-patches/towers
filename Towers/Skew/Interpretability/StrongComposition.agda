{-
  When can we discard the intermediate slack? Fix a lower witness.
  Can we extend it in two ways by choosing slack and an upper
  witness? If so, we may need to remember which choice we made.

  Suppose the lower debugger reports a bytecode address. Can the
  source debugger read it now and also after finishing a store?
  Even two identity layers can admit both choices. See
  Counterexamples.SkewInterpretability.

  Assume strong interpretability below and faithful interpretability
  above. The stack is strongly interpretable exactly when each lower
  witness has at most one extension in its direction. Evidence that
  the slack meets its budget counts as part of the choice.

  DeterministicSlack gives a condition we can check on each layer
  separately and proves that the stack inherits it.

  We also test full embeddings of the two concrete legs separately.
  These compose when the middle states must coincide. With slack,
  InterfaceEmbeddings requires unique extensions of transitions
  as well as of states wherever the endpoints have been supplied.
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

  module _ (hi : TransitionCorrespondence U) (lo : TransitionCorrespondence L) where
    private rel = compositeCorrespondence U L up down hi lo

    -- Faithful interpretability already handles transitions. Only
    -- the choice of endpoints at the interface remains to be checked.
    strongInterpretabilityCompose : FaithfulInterpretability U hi →
      StrongInterpretability L lo → UniqueExtensions →
      StrongInterpretability B.composite rel
    strongInterpretabilityCompose upper ((r , o) , lower) (dr , uo) =
      (isEmbedding-∘ r dr , isEmbedding-∘ o uo) ,
      faithfulInterpretabilityCompose U L up down hi lo upper lower

    uniqueExtensionsNecessary : UniqueEndpoints L →
      StrongInterpretability B.composite rel → UniqueExtensions
    uniqueExtensionsNecessary (r , o) ((cr , co) , _) =
      cancel-isEmbedding (F-ob lowerRealization) Lower.R.concreteState r cr ,
      cancel-isEmbedding (F-ob lowerObservation) Lower.O.concreteState o co
