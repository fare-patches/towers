{-
  From any state of the concrete computation, can we advance within
  budget to a state we can observe? From any state of the abstract
  computation, can we advance within budget to a state we can
  realize? We prove that each guarantee composes.
  The first layer keeps its original budget. The second layer's
  advance counts against a separate budget in the middle computation.

  Suppose a debugger can always reach a bytecode boundary within
  five machine instructions. From there a bytecode interpreter can
  always reach a source statement boundary within two bytecode steps.
  The machine can stop after those five instructions or fewer.
  The interpreter does the remaining work while the machine waits.

  In the comma composite, the bytecode transition is the lag connecting
  the two observations. We prove that giving an observation in each
  layer in turn is equivalent to giving one composite observation
  with that lag. For realization the layers trade places.

  This tells us which states we can reach. Observability in
  Towers.Observation also accounts for the effects of the transition
  since a previous observation.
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
open import Towers.Skew.Base
open import Towers.Skew.Lag using (After; now)
open import Towers.Comma using (restrictedCommaCompose)
open import Towers.Skew.Budget using (module Budgeted)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} where
  -- Read I from A to C in either direction of travel. Starting at a
  -- in A, take a transition that passes S to a state related by I to
  -- some state in C. TotalAfter supplies this choice for every a.
  -- ObservationWitness takes a fiber on the right, so we reverse I
  -- to ask for a witness at the endpoint in A.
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

    -- AfterPrefix names the endpoint b of f and records a path p
    -- from the A-state of witness x to b. DirectPrefix uses that
    -- A-state as the endpoint directly. Transport f together with
    -- its evidence sf along the reverse of p to get the same choice.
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

  -- On the way up we may advance the concrete computation before observation.
  -- On the way down we may advance the abstract computation before realization.
  TotalObservation : SkewImplementation A C → Test C → Type ℓ
  TotalObservation I = TotalAfter (observe I)

  TotalRealization : SkewImplementation A C → Test A → Type ℓ
  TotalRealization I = TotalAfter (realize I)

module _ {ℓ} (C : Computation {ℓ}) where
  -- A computation represents its own state immediately if S allows
  -- doing nothing.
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
      -- The first choice u gives a witness x. Its M-state is where
      -- we start the second search, even when travelling upwards.
      next : AfterPrefix U first a → Category.ob M
      next (_ , _ , _ , x , _) = VU.concrete x

      -- Keep the first transition f from a to z and its evidence sf.
      -- Store the middle transition d and its evidence sd with the two
      -- witnesses x and y. Unpacking recovers both choices verbatim.
      pack : Iso
        (Σ[ u ∈ AfterPrefix U first a ] DirectPrefix L middle (next u))
        (AfterPrefix (restrictedCommaCompose U L middle) first a)
      pack .Iso.fun ((z , f , sf , x , p) , y , d , sd) =
        z , f , sf , (((x , y) , d) , sd) , p
      pack .Iso.inv (z , f , sf , (((x , y) , d) , sd) , p) =
        (z , f , sf , x , p) , y , d , sd
      pack .Iso.sec _ = refl
      pack .Iso.ret _ = refl

    afterComposeEquiv :
      (Σ[ u ∈ AfterPrefix U first a ] AfterPrefix L middle (next u)) ≃
      AfterPrefix (restrictedCommaCompose U L middle) first a
    afterComposeEquiv = isoToEquiv (compIso
      (Σ-cong-iso-snd (λ u → afterPrefixIso L middle (next u))) pack)

  -- Only the middle states produced by the first span need coverage.
  totalAfterCompose : {first : Test A} {middle : Test M} →
    TotalAfter U first →
    (∀ x → AfterPrefix L middle (VU.concrete x)) →
    TotalAfter (restrictedCommaCompose U L middle) first
  totalAfterCompose {first} {middle} hi lo a with hi a
  ... | u@(_ , _ , _ , x , _) =
    equivFun (afterComposeEquiv first middle a) (u , lo x)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) where
  private module B = Budgeted U L up down

  -- Observation starts below. S tests the concrete transition, up the
  -- middle transition needed before the upper layer can read its state.
  totalObservationCompose : {S : Test C} →
    TotalObservation U up → TotalObservation L S →
    TotalObservation B.composite S
  totalObservationCompose {S} hi lo =
    totalAfterCompose (observe L) (observe U) {S} {up} lo
      (λ x → hi (View.concrete (observe L) x))

  -- Realization starts above. S tests the abstract transition, down the
  -- middle transition needed before the lower layer can resume.
  totalRealizationCompose : {S : Test A} →
    TotalRealization U S → TotalRealization L down →
    TotalRealization B.composite S
  totalRealizationCompose {S} hi lo =
    totalAfterCompose (realize U) (realize L) {S} {down} hi
      (λ x → lo (View.concrete (realize U) x))
