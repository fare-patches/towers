{-
  Can we reach a crossing point from every state? A collector
  might let us inspect the heap only between collections. Starting
  halfway through one, we must first finish it within the allowed
  budget. We keep the transition and the point we reached.

  TotalObservation starts at any concrete state. TotalRealization
  starts at any abstract state. Neither has a previous crossing
  to account for. Observability and Realizability ask how a whole
  run since a previous crossing looks at the other level.

  For two layers, only the middle states the first layer actually
  produces need a way out. The second advance stays in the middle
  as slack. It costs nothing against the first layer's budget.
  See Examples.DisjointSafePoints for a case where requiring every
  middle state to have a way out would rule out the composite.
-}
module Towers.Skew.Totality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Span.Base using (idSpan)
open import Towers.Crossability using (Departures)
open import Towers.Journey
open import Towers.Test
import Towers.Skew.Base as K
open import Towers.Skew.Composition using (module Stack)
open import Towers.Comma using (restrictedCommaCompose)

module _ {ℓ} {Home Away : Computation {ℓ}} where
  -- Choose a crossing and a transition to it from each input.
  TotalAfter : Journey Home Away → Test Home → Type ℓ
  TotalAfter I S = ∀ a → Departures I S a

module _ {ℓ} (Home : Computation {ℓ}) where
  -- The identity journey can depart immediately if the test allows it.
  totalAfterId : (S : Test Home) → (∀ {x} → S (Category.id Home {x})) →
    TotalAfter (idSpan Home) S
  totalAfterId S ids x = x , Category.id Home , ids

module _ {ℓ} {A C : Computation {ℓ}} where
  TotalObservation : K.SkewImplementation A C → Test C → Type ℓ
  TotalObservation I = TotalAfter (K.observe I)

  TotalRealization : K.SkewImplementation A C → Test A → Type ℓ
  TotalRealization I = TotalAfter (K.realize I)

-- Travel in either direction, taking U first and L second.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Journey A M) (L : Journey M C) where
  private module First = Journey U

  -- A departure through both layers records exactly the two
  -- departures in sequence, including the evidence for each test.
  afterComposeEquiv : (first : Test A) (middle : Test M) (a : Category.ob A) →
    (Σ[ u ∈ Departures U first a ] Departures L middle (First.awayState (u .fst))) ≃
    Departures (restrictedCommaCompose U L middle) first a
  afterComposeEquiv first middle a = isoToEquiv (iso
    (λ { ((x , f , sf) , y , d , sd) → (((x , y) , d) , sd) , f , sf })
    (λ { ((((x , y) , d) , sd) , f , sf) → (x , f , sf) , y , d , sd })
    (λ _ → refl) (λ _ → refl))

  totalAfterCompose : {first : Test A} {middle : Test M} →
    TotalAfter U first →
    (∀ x → Departures L middle (First.awayState x)) →
    TotalAfter (restrictedCommaCompose U L middle) first
  totalAfterCompose {first} {middle} start finish a =
    equivFun (afterComposeEquiv first middle a) (start a , finish (start a .fst))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : K.SkewImplementation A M) (L : K.SkewImplementation M C)
         (up down : Test M) where
  open Stack U L up down

  -- A stacked point always lists the lower layer first, whichever
  -- way we travel. Going up, the machine advance f stays outside.
  totalObservationCompose : {S : Test C} →
    TotalObservation U up → TotalObservation L S → TotalObservation stack S
  totalObservationCompose hi lo c with lo c
  ... | v , f , sf = (v , hi (Journey.awayState (K.observe L) v)) , f , sf

  -- Going down, the source advance f stays outside.
  totalRealizationCompose : {S : Test A} →
    TotalRealization U S → TotalRealization L down → TotalRealization stack S
  totalRealizationCompose hi lo a with hi a
  ... | r , f , sf with lo (Journey.awayState (K.realize U) r)
  ... | s , d , sd = (s , r , d , sd) , f , sf
