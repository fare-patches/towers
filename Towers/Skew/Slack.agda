{-
  A machine has reached c. Where can we next observe it? From
  which realization could it have reached c? Both transitions
  go forward. The second question concerns the past, even when
  executing the machine backwards would be impossible.

  UniqueSlack says that each question has at most one answer.
  An answer includes the crossing point, the transition and the
  evidence that it passes its test. There may be no answer at all
  (Examples.ObservationPolicies).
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
  open SkewImplementation I using (R)

  NextObservation : Test C → Category.ob C → Type ℓ
  NextObservation = Departures (Skew.observe I)

  -- Why look back? Suppose we know where the lower layer resumed.
  -- That fixes a middle state c. The upper layer may have realized
  -- the program earlier and advanced to c before handing over.
  -- The composite realization point records both the upper point
  -- and that advance. If two such histories fit c, the same machine
  -- state can stand for two different composite realization points.
  -- This is why stackUniqueEndpoints in Skew.Interpretability needs
  -- uniqueness of PreviousRealization in the upper layer.
  PreviousRealization : Test C → Category.ob C → Type ℓ
  PreviousRealization down c =
    Σ[ r ∈ R.ob ] Σ[ d ∈ C [ R.concreteState r , c ] ] down d

  -- Uniqueness includes the transition and the evidence for its budget.
  UniqueSlack : Test C → Test C → Type ℓ
  UniqueSlack up down =
    (∀ c → isProp (NextObservation up c)) × (∀ c → isProp (PreviousRealization down c))

module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module L = SkewImplementation L
    open Stack U L up down

  -- Group each machine point with its own advance first. Uniqueness
  -- below then fixes the state where we apply uniqueness above.
  uniqueSlackCompose : (outerUp outerDown : Test C) →
    UniqueSlack U up down → UniqueSlack L outerUp outerDown → UniqueSlack stack outerUp outerDown
  uniqueSlackCompose _ _ (next , prev) (next′ , prev′) =
    (λ c → isPropRetract (λ { ((v , w) , t) → (v , t) , w })
       (λ { ((v , t) , w) → (v , w) , t }) (λ _ → refl)
       (isPropΣ (next′ c) λ x → next (L.O.abstractState (x .fst)))) ,
     (λ c → isPropRetract (λ { ((s , w) , t) → (s , t) , w })
       (λ { ((s , t) , w) → (s , w) , t }) (λ _ → refl)
       (isPropΣ (prev′ c) λ x → prev (L.R.abstractState (x .fst))))
