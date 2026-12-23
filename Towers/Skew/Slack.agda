{-
  From a machine state c, how far may we advance to observe the program?
  We may be allowed to read a flag immediately or to finish a pending
  store first. The two observations can report different values.

  UniqueSlack allows at most one observation point, advance and proof
  that the advance passes the test. TotalObservationReachability supplies
  an answer at every state. Neither implies the other (Examples.ObservationPolicies).
-}
module Towers.Skew.Slack where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΣ; isPropRetract)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Crossability using (Departures)
open import Towers.Journey
open import Towers.Test
import Towers.Skew.Base as Skew
open Skew using (SkewImplementation)
open import Towers.Skew.Composition using (module Stack)

-- No advance. Even when the two states agree, a transition
-- between them might still emit an event. Require the identity.
-- The endpoint path is part of the witness. When objects do not form
-- a set, distinct paths can identify f with the identity, so this test
-- need not be a proposition.
identitySlack : ∀ {ℓ} (C : Computation {ℓ}) → Test C
identitySlack C {x} {y} f =
  Σ[ p ∈ y ≡ x ] PathP (λ i → C [ x , p i ]) f (Category.id C)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = Departures (Skew.observe I)

  -- We keep the realization point chosen on resumption. Only the
  -- observation must be unambiguous when we reconstruct the run.
  UniqueSlack : Test C → Type ℓ
  UniqueSlack up = ∀ c → isProp (NextObservation up c)

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module L = SkewImplementation L
    open Stack U L up down

  -- Group each machine point with its own advance first. Uniqueness
  -- below then fixes the state where we apply uniqueness above.
  uniqueSlackCompose : (outerUp : Test C) →
    UniqueSlack U up → UniqueSlack L outerUp → UniqueSlack stack outerUp
  uniqueSlackCompose _ hi lo c =
    isPropRetract (λ { ((v , w) , t) → (v , t) , w })
      (λ { ((v , t) , w) → (v , w) , t }) (λ _ → refl)
      (isPropΣ (lo c) λ x → hi (L.O.abstractState (x .fst)))
