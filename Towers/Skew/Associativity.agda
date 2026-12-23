{-
  Stacking three skew implementations gives the same bridge runs
  whichever two layers we compose first. Each interface keeps its
  own common future. Regrouping changes neither future, nor the
  advances leading to it, nor the budgets at the crossings.
  Given the same three procedures, we also get the same chosen
  observations and realizations.
-}
module Towers.Skew.Associativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (SpanIso; spanIso)
open import Towers.Bridge
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Composition using (module Stack)

open Functor

module Regroup {ℓ} {A M N C : Computation {ℓ}}
  (U : SkewImplementation A M) (V : SkewImplementation M N)
  (L : SkewImplementation N C) (upM downM : Test M) (upN downN : Test N) where
  private
    module UV = Stack U V upM downM
    module VL = Stack V L upN downN
    module X = Stack UV.stack L upN downN
    module Y = Stack U VL.stack upM downM
    module Left = SkewImplementation X.stack
    module Right = SkewImplementation Y.stack

    -- Each square equates a pair of intermediate transitions.
    -- Once their sides agree, the evidence of commutation agrees too.
    square : (D : Computation {ℓ}) → ∀ {a b c d}
      {f g : D [ a , b ] × D [ c , d ]} → isProp (f ≡ g)
    square D = isSet× (Category.isSetHom D) (Category.isSetHom D) _ _

  -- Keep the three local states u, v, l and the two futures m, n.
  -- The advances p, q and commuting squares s, t stay at their interfaces.
  regroup : Functor Left.B Right.B
  regroup .F-ob ((((((u , v) , m) , p) , l) , n) , q) =
    ((u , (((v , l) , n) , q)) , m) , p
  regroup .F-hom ((((((f , g) , i) , s) , h) , j) , t) =
    ((f , (((g , h) , j) , t)) , i) , s
  regroup .F-id = ΣPathP
    (ΣPathP (ΣPathP (refl , ΣPathP (refl , isProp→PathP (λ _ → square N) _ _)) , refl) ,
     isProp→PathP (λ _ → square M) _ _)
  regroup .F-seq _ _ = ΣPathP
    (ΣPathP (ΣPathP (refl , ΣPathP (refl , isProp→PathP (λ _ → square N) _ _)) , refl) ,
     isProp→PathP (λ _ → square M) _ _)

  -- Put the upper two layers together again.
  undo : Functor Right.B Left.B
  undo .F-ob (((u , (((v , l) , n) , q)) , m) , p) =
    (((((u , v) , m) , p) , l) , n) , q
  undo .F-hom (((f , (((g , h) , j) , t)) , i) , s) =
    (((((f , g) , i) , s) , h) , j) , t
  undo .F-id = ΣPathP
    (ΣPathP (ΣPathP (ΣPathP (refl , isProp→PathP (λ _ → square M) _ _) , refl) , refl) ,
     isProp→PathP (λ _ → square N) _ _)
  undo .F-seq _ _ = ΣPathP
    (ΣPathP (ΣPathP (ΣPathP (refl , isProp→PathP (λ _ → square M) _ _) , refl) , refl) ,
     isProp→PathP (λ _ → square N) _ _)

  -- The bridge isomorphism preserves both outside projections.
  bridgeAssoc : SpanIso Left.bridgeSpan Right.bridgeSpan
  -- Repacking twice restores every field, including the squares.
  bridgeAssoc = spanIso regroup undo
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))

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

  -- Both crossings name the corresponding states of the regrouped bridge.
  realizeAtAssoc : ∀ r → regroup ⟅ Left.realizeAt r ⟆ ≡
    Right.realizeAt (Iso.fun realizationAssoc r)
  realizeAtAssoc _ = refl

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
    (hi : Observability U upM) (mid : Observability V upN) (lo : Observability L S)
    (r : Left.R.ob) {z} (f : C [ Left.R.concreteState r , z ]) →
    regroupObservation {S} r f
      (X.observabilityCompose {S} (UV.observabilityCompose {upN} hi mid) lo r f) ≡
    Y.observabilityCompose {S} hi (VL.observabilityCompose {S} mid lo)
      (Iso.fun realizationAssoc r) f
  -- Both calls observe from the bottom up, adding the same incoming
  -- advance to each intermediate report.
  observationsAgree hi mid lo (l , (v , u , d , _) , e , _) f with lo l f
  ... | _ , h , _ with mid v (e ⋆⟨ N ⟩ SkewImplementation.abstractTransition L h)
  ... | _ , g , _ with hi u (d ⋆⟨ M ⟩ SkewImplementation.abstractTransition V g)
  ... | _ , _ , _ = refl

  -- Carry the chosen realization in the opposite direction of travel.
  regroupRealization : ∀ {S : Test A} (o : Left.O.ob) {z}
    (f : A [ Left.O.abstractState o , z ]) →
    Realize.Trip X.stack S (Left.observeAt o) f →
    Realize.Trip Y.stack S (Right.observeAt (Iso.fun observationAssoc o)) f
  regroupRealization o f (r , g , rest) = Iso.fun realizationAssoc r , regroup ⟪ g ⟫ , rest

  -- Regrouping also preserves the concrete answer to an abstract request.
  realizationsAgree : ∀ {S : Test A}
    (hi : Realizability U S) (mid : Realizability V downM) (lo : Realizability L downN)
    (o : Left.O.ob) {z} (f : A [ Left.O.abstractState o , z ]) →
    regroupRealization {S} o f
      (X.realizabilityCompose {S} (UV.realizabilityCompose {S} hi mid) lo o f) ≡
    Y.realizabilityCompose {S} hi (VL.realizabilityCompose {downM} mid lo)
      (Iso.fun observationAssoc o) f
  -- Realize from the top down. Each layer receives the very same request.
  realizationsAgree hi mid lo (l , (v , u , d , _) , e , _) f with hi u f
  ... | _ , h , _ with mid v (d ⋆⟨ M ⟩ SkewImplementation.concreteTransition U h)
  ... | _ , g , _ with lo l (e ⋆⟨ N ⟩ SkewImplementation.concreteTransition V g)
  ... | _ , _ , _ = refl
