{-
  When two layers meet at exactly the same middle state, canonical
  crossings compose. When they can advance in between, check the
  interface in each direction. A lower witness may admit at most
  one extension by a lag and an upper witness. Between two such
  extensions every lower transition must extend in exactly one way.

  Suppose the lower debugger reports a bytecode address. Can the
  source debugger read it now and also after finishing a store?
  If both choices are allowed they can give different source states.
  Even two identity layers can fail this test. See
  Counterexamples.SkewInterpretability.

  Forgetting the lag and the upper witness projects the composite
  onto the lower witnesses. Each concrete leg factors through this
  projection. Since the lower leg is a full embedding, the composite
  leg is a full embedding exactly when the projection is one.
-}
module Towers.Skew.CanonicalCrossings.Composition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (compEquiv; lCancelIsEquiv)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; cancel-isEmbedding)
open import Cubical.Data.Sigma
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Cubical.Categories.Instances.PathPullback using (module PathPullback)
open import Cubical.Categories.Span.Relation using (fullyFaithfulLeftCompose)
open import Towers.Interpretability using (FullEmbedding; canonicalInterpretabilityCompose)
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.CanonicalCrossings using (CanonicalCrossings)

open Functor
open SkewImplementation

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  -- Match realizations from U to L and observations from L to U.
  -- Neither match records an intervening middle transition.
  composeExact : SkewImplementation A C
  composeExact .realize = realize U I⋆ realize L
  composeExact .observe = observe L I⋆ observe U

  canonicalCrossingsExact : CanonicalCrossings U → CanonicalCrossings L →
    CanonicalCrossings composeExact
  canonicalCrossingsExact (ur , uo) (lr , lo) =
    canonicalInterpretabilityCompose (realize U) (realize L) ur lr ,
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
  CanonicalInterface : Type ℓ
  CanonicalInterface = FullEmbedding lowerRealization × FullEmbedding lowerObservation

  canonicalCrossingsCompose : CanonicalCrossings L → CanonicalInterface → CanonicalCrossings B.composite
  canonicalCrossingsCompose (r , o) (downOK , upOK) =
    stack lowerRealization Lower.R.concreteLeg downOK r ,
    stack lowerObservation Lower.O.concreteLeg upOK o

  canonicalInterfaceNecessary : CanonicalCrossings L → CanonicalCrossings B.composite → CanonicalInterface
  canonicalInterfaceNecessary (r , o) (bothR , bothO) =
    cancel lowerRealization Lower.R.concreteLeg r bothR ,
    cancel lowerObservation Lower.O.concreteLeg o bothO
