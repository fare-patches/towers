{-
  We can compose three skew implementations in either order
  and get the same answers to the same requests for observation
  or realization, provided we use the same procedures at each layer.

  Each time we add a layer, the new crossing point includes
  the previous one. Thus either grouping internalizes the same
  simplicity tests, one per intermediate computation in each
  direction. Regrouping merely rearranges the common futures,
  the advances leading to them and the evidence that each
  advance passes its own test at the crossing.
-}
module Towers.Skew.Associativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Cospan using (module CospanAssoc)
open import Towers.Bridge
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

open Functor

module Regroup {ℓ} {A M N C : Computation {ℓ}}
  (U : SkewImplementation A M) (V : SkewImplementation M N)
  (L : SkewImplementation N C)
  (toObservationM toRealizationM : Test M) (toObservationN toRealizationN : Test N) where
  private
    module UV = Stack U V toObservationM toRealizationM
    module VL = Stack V L toObservationN toRealizationN
    module X = Stack UV.stack L toObservationN toRealizationN
    module Y = Stack U VL.stack toObservationM toRealizationM
    module Left = SkewImplementation X.stack
    module Right = SkewImplementation Y.stack

  -- Each intermediate computation retains its own cospan.
  open CospanAssoc (SkewImplementation.bridge U)
                   (SkewImplementation.bridge V)
                   (SkewImplementation.bridge L)
    public using (regroup; undo) renaming (assoc to bridgeAssoc)

  -- Each realization keeps the same two downward advances and certificates.
  realizationAssoc : Iso Left.RealizationPoint Right.RealizationPoint
  realizationAssoc = iso
    (λ { (l , (v , u , m) , n) → (l , v , n) , u , m })
    (λ { ((l , v , n) , u , m) → l , (v , u , m) , n })
    (λ _ → refl) (λ _ → refl)

  -- The same rearrangement keeps both upward advances at observation.
  observationAssoc : Iso Left.ObservationPoint Right.ObservationPoint
  observationAssoc = iso
    (λ { (l , (v , u , m) , n) → (l , v , n) , u , m })
    (λ { ((l , v , n) , u , m) → l , (v , u , m) , n })
    (λ _ → refl) (λ _ → refl)

  -- Regrouping a realization point preserves its bridge state.
  realizeAtAssoc : ∀ r → regroup ⟅ Left.realizeAt r ⟆ ≡
    Right.realizeAt (Iso.fun realizationAssoc r)
  realizeAtAssoc _ = refl

  -- Regrouping an observation point also preserves its bridge state.
  observeAtAssoc : ∀ o → regroup ⟅ Left.observeAt o ⟆ ≡
    Right.observeAt (Iso.fun observationAssoc o)
  observeAtAssoc _ = refl

  -- Keep the chosen endpoint, bridge run, continuation and budget proof.
  -- The outside legs are unchanged, so the same equation still applies.
  regroupObservation : ∀ {S : Test C} (r : Left.R.ob) {z}
    (f : C [ Left.R.concreteState r , z ]) →
    Observe.Trip X.stack S (Left.realizeAt r) f →
    Observe.Trip Y.stack S (Right.realizeAt (Iso.fun realizationAssoc r)) f
  regroupObservation r f (o , g , rest) = Iso.fun observationAssoc o , regroup ⟪ g ⟫ , rest

  -- The same three observers give the same answer in either grouping.
  observationsAgree : ∀ {S : Test C}
    (hi : Observability U toObservationM) (mid : Observability V toObservationN) (lo : Observability L S)
    (r : Left.R.ob) {z} (f : C [ Left.R.concreteState r , z ]) →
    regroupObservation {S} r f
      (X.observabilityCompose {S} (UV.observabilityCompose {toObservationN} hi mid) lo r f) ≡
    Y.observabilityCompose {S} hi (VL.observabilityCompose {S} mid lo)
      (Iso.fun realizationAssoc r) f
  -- Both calls observe from the bottom up, adding the same incoming
  -- advance to each intermediate report.
  observationsAgree hi mid lo (l , (v , u , uv , _) , vl , _) f with lo l f
  ... | _ , h , _ with mid v (vl ⋆⟨ N ⟩ SkewImplementation.abstractTransition L h)
  ... | _ , g , _ with hi u (uv ⋆⟨ M ⟩ SkewImplementation.abstractTransition V g)
  ... | _ , _ , _ = refl

  -- Carry the chosen realization in the opposite direction of travel.
  regroupRealization : ∀ {S : Test A} (o : Left.O.ob) {z}
    (f : A [ Left.O.abstractState o , z ]) →
    Realize.Trip X.stack S (Left.observeAt o) f →
    Realize.Trip Y.stack S (Right.observeAt (Iso.fun observationAssoc o)) f
  regroupRealization o f (r , g , rest) = Iso.fun realizationAssoc r , regroup ⟪ g ⟫ , rest

  -- Regrouping also preserves the concrete answer to an abstract request.
  realizationsAgree : ∀ {S : Test A}
    (hi : Realizability U S) (mid : Realizability V toRealizationM) (lo : Realizability L toRealizationN)
    (o : Left.O.ob) {z} (f : A [ Left.O.abstractState o , z ]) →
    regroupRealization {S} o f
      (X.realizabilityCompose {S} (UV.realizabilityCompose {S} hi mid) lo o f) ≡
    Y.realizabilityCompose {S} hi (VL.realizabilityCompose {toRealizationM} mid lo)
      (Iso.fun observationAssoc o) f
  -- Realize from the top down. Each layer receives the very same request.
  realizationsAgree hi mid lo (l , (v , u , vu , _) , lv , _) f with hi u f
  ... | _ , h , _ with mid v (vu ⋆⟨ M ⟩ SkewImplementation.concreteTransition U h)
  ... | _ , g , _ with lo l (lv ⋆⟨ N ⟩ SkewImplementation.concreteTransition V g)
  ... | _ , _ , _ = refl
