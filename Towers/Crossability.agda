{-
  Can we carry out a request made at Home by doing the work Away?

  A crossing point is a place where we can switch computations.
  It generalizes the familiar safe point of a simple implementation.
  The usual notion of a safe point assumes that the two computations
  synchronize there. The same bridge state pairs a concrete state with
  its abstract meaning, whether we observe the machine or resume it.

  In a skew implementation, either crossing may take extra work.
  We may have to advance the program to explain what the machine
  did, or advance the machine to carry out a program request.
  When stacking layers, we may even have to advance both accounts
  of the middle computation to reach a common future.

  The two computations may never synchronize at all. Yet by comparing
  whole runs between crossing points, we can still recognize that
  they implement the same computation.

  The caller supplies a departure point and a transition at Home
  that passes the test P. Crossability lets us choose an arrival
  point and a bridge transition that does exactly what was requested
  at Home. The work done Away must pass the test Q.

  We may first have to reach a departure point. For instance, we
  may have to finish a database transaction before we can switch.
  CrossingPointReachability lets us do so after any run at Home from
  a designated starting point. Only the extra work must pass S.

  TotalCrossability lets us request a switch from any state at Home.
  What counts as a crossing depends on who wants to switch and why.
  The kernel may preempt a thread at any instruction boundary.
  It must be able to save enough machine state to resume the thread
  without asking it to execute another instruction first.

  A metaprogram inspecting the same thread may need its source-level
  continuation. It might allow the thread to finish a transaction,
  or require that it produce no further output before the switch.
  Each reflective interface can have its own abstract computation,
  crossing points and test for admissible slack.
-}
module Towers.Crossability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Modalities.Family using (ModalFamily; identityFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Cubical.Categories.Span.Base using (idSpan)
open import Towers.Journey
open import Towers.Test

module From {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
            {D : Type ℓ} (depart : D → Journey.B.ob I) where
  open Journey I

  -- Choose where to leave and how to get there. Only this initial
  -- transition must pass S. The caller may already be at a departure point.
  Departures : Test Home → Category.ob Home → Type ℓ
  Departures S a = Σ[ x ∈ D ] Σ[ p ∈ Home [ a , homeState (depart x) ] ] S p

  -- From every state at Home, choose how to reach a departure
  -- point within S. This covers even states we cannot reach from
  -- an earlier crossing. Crossability below asks what requests
  -- we can carry out once we get there.
  TotalCrossability : Test Home → Type ℓ
  TotalCrossability S = ∀ a → Departures S a

module To {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
          {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I

  -- The chosen arrival must represent z. Reaching z alone would
  -- allow another transition with the same endpoints as f.
  Crossing : Test Away → (x : B.ob) {z : Category.ob Home} →
    Home [ homeState x , z ] → Type ℓ
  Crossing Q x {z} f =
    Σ[ y ∈ R ] Σ[ g ∈ B [ x , arrive y ] ] Q (awayTransition g) ×
      (Σ[ p ∈ homeState (arrive y) ≡ z ] PathP (λ i → Home [ homeState x , p i ])
        (homeTransition g) f)

module Between {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
               {D R : Type ℓ} (depart : D → Journey.B.ob I) (arrive : R → Journey.B.ob I) where
  open Journey I
  open From I depart public
  open To I arrive public

  -- We started at x and reached z at Home. Where can we cross next?
  -- In a skew implementation we may have arrived by observation and
  -- need a realization point to leave. Only states reachable from
  -- the given starting points matter here. TotalCrossability covers every input.
  CrossingPointReachability : Test Home → Type ℓ
  CrossingPointReachability S = (x : D) {z : Category.ob Home} →
    Home [ homeState (depart x) , z ] → From.Departures I arrive S z

  -- P selects the requests we promise to handle. Apply the modality
  -- to each answer separately so we can also express mere existence.
  module _ (F : ModalFamily) where
    open Modality (ModalFamily.modalityAt F {ℓ}) using (◯)

    ◯Crossability : Test Home → Test Away → Type ℓ
    ◯Crossability P Q = (x : D) {z : Category.ob Home}
      (f : Home [ homeState (depart x) , z ]) → P f → ◯ (Crossing Q (depart x) f)

  -- Supply a crossing for every selected request.
  Crossability = ◯Crossability identityFamily

-- In a simple implementation we may depart and arrive at any bridge state.
module Simple {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) =
  Between I (λ x → x) (λ y → y)

open Simple public

module _ {ℓ} (Home : Computation {ℓ}) where
  -- The identity journey can depart immediately if the test allows it.
  totalCrossabilityId : (S : Test Home) → (∀ {x} → S (Category.id Home {x})) →
    TotalCrossability (idSpan Home) S
  totalCrossabilityId S ids x = x , Category.id Home , ids
