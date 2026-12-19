{-
  Totality after an admissible prefix is a property of a directed span.
  Observation uses it upwards and realization downwards. The second
  prefix supplies the comma witness. The first prefix is unchanged.

  This covers states. Observability in Towers.Observation additionally
  accounts for the effects since a previous observation.
-}
module Towers.Skew.Totality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Completeness
open import Towers.Skew.Base
open import Towers.Skew.Lag using (After; now; bind)
open import Towers.Skew.Budget using (withLag; module Budgeted)
open import Towers.Skew.RoundTrip

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  AfterPrefix : Implementation A C → Test A → Category.ob A → Type ℓ
  AfterPrefix I S = After A S (View.ObservationWitness (converseSpan I))

  TotalAfter : Implementation A C → Test A → Type ℓ
  TotalAfter I S = ∀ a → AfterPrefix I S a

module _ {ℓ} {A C : Computation {ℓ}} where
  module _ (I : Implementation A C) (S : Test A) (a : Category.ob A) where
    private
      open View I
      open Iso

      step : Category.ob A → Category.ob A → Type ℓ
      step b c = Σ[ f ∈ A [ b , c ] ] S f

    DirectPrefix : Type ℓ
    DirectPrefix = Σ[ x ∈ View.O.ob I ] step a (View.φ I ⟅ x ⟆)

    afterPrefixIso : Iso (AfterPrefix I S a) DirectPrefix
    afterPrefixIso .fun (b , f , sf , x , p) =
      x , subst (step a) (sym p) (f , sf)
    afterPrefixIso .inv (x , f , sf) = φ ⟅ x ⟆ , f , sf , x , refl
    afterPrefixIso .sec (x , d) i = x , substRefl {B = step a} d i
    afterPrefixIso .ret (b , f , sf , x , p) i =
      let d = subst-filler (step a) (sym p) (f , sf) (~ i)
      in p i , d .fst , d .snd , x , λ j → p (i ∧ j)

  TotalObservation : SkewImplementation A C → Test C → Type ℓ
  TotalObservation I = TotalAfter (observe I)

  TotalRealization : SkewImplementation A C → Test A → Type ℓ
  TotalRealization I = TotalAfter (realize I)

  -- The unit starts at an arbitrary abstract state. Its prefix must
  -- pass the requested test. Neither triangle is needed.
  realizationFromTrips : (I : SkewImplementation A C) (S : Test A) →
    (t : ∀ a → RoundTrip I a) → (∀ a → S (RoundTrip.prefix (t a))) →
    TotalRealization I S
  realizationFromTrips I S t ok a =
    _ , RoundTrip.prefix (t a) , ok a , RoundTrip.start (t a) , refl

module _ {ℓ} (C : Computation {ℓ}) where
  totalAfterId : (S : Test C) → (∀ {x} → S (Category.id C {x})) →
    TotalAfter (idImpl C) S
  totalAfterId S ids c = now C S ids (c , refl)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Implementation A M) (L : Implementation M C) where
  private
    module VU = View U

  -- The two After witnesses live in different computations. The
  -- second transition becomes the comma lag, with its test evidence.
  -- Within one computation, bind instead composes the transitions.
  module _ (first : Test A) (middle : Test M) (a : Category.ob A) where
    private
      next : AfterPrefix U first a → Category.ob M
      next (_ , _ , _ , x , _) = VU.concrete x

      pack : Iso
        (Σ[ u ∈ AfterPrefix U first a ] DirectPrefix L middle (next u))
        (AfterPrefix (withLag U L middle) first a)
      pack .Iso.fun ((z , f , sf , x , p) , y , d , sd) =
        z , f , sf , (((x , y) , d) , sd) , p
      pack .Iso.inv (z , f , sf , (((x , y) , d) , sd) , p) =
        (z , f , sf , x , p) , y , d , sd
      pack .Iso.sec _ = refl
      pack .Iso.ret _ = refl

    afterComposeEquiv :
      (Σ[ u ∈ AfterPrefix U first a ] AfterPrefix L middle (next u)) ≃
      AfterPrefix (withLag U L middle) first a
    afterComposeEquiv = isoToEquiv (compIso
      (Σ-cong-iso-snd (λ u → afterPrefixIso L middle (next u))) pack)

  -- Only the middle states produced by the first span need coverage.
  totalAfterCompose : {first : Test A} {middle : Test M} →
    TotalAfter U first →
    (∀ x → AfterPrefix L middle (VU.concrete x)) →
    TotalAfter (withLag U L middle) first
  totalAfterCompose {first} {middle} hi lo a with hi a
  ... | u@(_ , _ , _ , x , _) =
    equivFun (afterComposeEquiv first middle a) (u , lo x)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private module B = Budgeted U L up down

  totalObservationCompose : {S : Test C} →
    TotalObservation U up → TotalObservation L S →
    TotalObservation B.composite S
  totalObservationCompose {S} hi lo =
    totalAfterCompose (observe L) (observe U) {S} {up} lo
      (λ x → hi (View.concrete (observe L) x))

  totalRealizationCompose : {S : Test A} →
    TotalRealization U S → TotalRealization L down →
    TotalRealization B.composite S
  totalRealizationCompose {S} hi lo =
    totalAfterCompose (realize U) (realize L) {S} {down} hi
      (λ x → lo (View.concrete (realize U) x))

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C) where
  private
    below = converseSpan (observe L)
    module VL = View below
    module VC = View (converseSpan (observe (composeExact U L)))

  -- The lift must start at the actual lower observation. A lift in
  -- the realization span alone cannot be used here for a skew layer.
  totalObservationExactCompose :
    {middle : Test M} {first second combined : Test C} →
    ComposableTests {C = C} first second combined →
    Completeness (converseSpan (observe L)) middle second →
    TotalObservation U middle → TotalObservation L first →
    TotalObservation (composeExact U L) combined
  totalObservationExactCompose {middle} {first} {second} {combined}
    combine lifting hi lo c =
    bind C {S = first} {T = second} {U = combined} combine (lo c) finish
    where
    finish : (z : Category.ob C) → VL.ObservationWitness z →
      After C second VC.ObservationWitness z
    finish z (v , p) with hi (VL.φ ⟅ v ⟆)
    ... | m , d , sd , u , q with lifting v d sd
    ... | w , g , sg , e , _ =
      subst (After C second VC.ObservationWitness) p
        (VL.concrete w , VL.effect g , sg , ((w , u) , e ∙ sym q) , refl)
