{-
  The unit picks two starting lags at a. Realization starts with the
  abstract prefix. Observation starts at the chosen realization with
  the concrete delay. Each request lands at the chosen pair for its
  destination, so the next request can use those same witnesses.

  A concrete transition need not be a translation. If it can be
  extended to one, the extension and the final delay together pay
  for the observation.
-}
module Towers.Skew.Coupled where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base using (Functor)
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness.Base using (Realization)
open import Towers.Skew.Base
open import Towers.Skew.RoundTrip
open import Towers.Skew.Execution
open import Towers.Skew.Prefix

open SkewImplementation
open RoundTripStructure
open RoundTrip

module Coupled {ℓ} {A C : Computation {ℓ}} {I : SkewImplementation A C}
               (trips : RoundTripStructure I) where
  private
    module A = Category A
    module C = Category C
    t = trips .unit

  module _ (S : Test A) (ok : ∀ a → S (t a .prefix)) where
    private module R = View (prefixed (realize I) S)

    realizationPoint : A.ob → R.O.ob
    realizationPoint a = (((a , t a .start) , t a .prefix) , ok a)

    realizeRequest : ∀ {a b} (h : A [ a , b ]) →
      Σ[ g ∈ R.O [ realizationPoint a , realizationPoint b ] ]
        (Functor.F-hom R.φ {realizationPoint a} {realizationPoint b} g ≡ h) ×
        (R.effect {realizationPoint a} {realizationPoint b} g ≡
          translate trips h)
    realizeRequest h with unitSquare trips h
    ... | ((g , _) , _) , p , _ , u = ((h , g) , p) , refl , u

  module _ (S : Test C) (ok : ∀ a → S (t a .delay)) where
    private module O = View (prefixed (observe I) S)

    observationPoint : A.ob → O.O.ob
    observationPoint a =
      (((representative trips a , t a .finish) , t a .delay) , ok a)

    observeTranslation : ∀ {a b} (h : A [ a , b ]) →
      Σ[ f ∈ O.O [ observationPoint a , observationPoint b ] ]
        (Functor.F-hom O.φ {observationPoint a} {observationPoint b} f ≡
          translate trips h) ×
        (O.effect {observationPoint a} {observationPoint b} f A.⋆
          t b .suffix ≡ t a .suffix A.⋆ h)
    observeTranslation {b = b} h with unitSquare trips h
    ... | ((_ , f) , square) , _ , q , u =
      ((translate trips h , f) , square ∙ cong (C._⋆ t b .delay) u) , refl , q

    ObserveFromRealizations : Type ℓ
    ObserveFromRealizations = ∀ a {z} (f : C [ representative trips a , z ]) →
      Realization (prefixed (observe I) S) (λ _ → Unit* {ℓ})
        (observationPoint a) f

    observeByExtension : (extra : Test C) →
      (∀ a {z} (f : C [ representative trips a , z ]) →
        Σ[ b ∈ A.ob ] Σ[ h ∈ A [ a , b ] ]
        Σ[ k ∈ C [ z , representative trips b ] ]
          extra k × (f C.⋆ k ≡ translate trips h)) →
      (∀ b {z} (k : C [ z , representative trips b ]) →
        extra k → S (k C.⋆ t b .delay)) →
      ObserveFromRealizations
    observeByExtension extra extend fits a {z} f with extend a f
    ... | b , h , k , sk , eq with observeTranslation h
    ... | ((_ , g) , square) , p , _ =
      let d = t b .delay
          q = square ∙ cong (C._⋆ d) (p ∙ sym eq) ∙ C.⋆Assoc f k d
      in (((z , t b .finish) , k C.⋆ d) , fits b k sk) ,
         ((f , g) , q) , tt* , refl , refl
