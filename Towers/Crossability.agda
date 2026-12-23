{-
  Crossability lets us carry out a request made at Home
  by doing the work Away.

  The caller supplies a departure point and a transition at Home
  that passes the test P. We choose an arrival point and a bridge
  transition that does exactly what was requested at Home.
  The work done Away must pass the test Q.

  A crossing point is a place where we can switch computations.
  It generalizes the familiar safe point of a straight implementation.
  The usual notion of a safe point assumes that the two computations
  synchronize there. The same bridge state pairs a concrete state with
  its abstract meaning, whether we observe the machine or resume it.

  In a skew implementation, either crossing may take extra work.
  We may have to advance the program to explain what the machine
  did, or advance the machine to carry out a program request.

  The two computations may never synchronize at all. Yet by comparing
  whole runs between crossing points, we can still recognize that
  they implement the same computation.

  We may first have to reach a departure point. For instance, we
  may have to finish a database transaction before we can switch.
  CrossingPointReachability lets us do so after any run at Home from
  a designated starting point. Only the extra work must pass S.

  A kernel that started a thread can keep its realization point.
  It may need to preempt the thread after any run from there,
  without letting it execute another instruction.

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
open import Towers.Journey
open import Towers.Test

module From {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
            {D : Type ℓ} (depart : D → Journey.B.ob I) where
  open Journey I

  -- Choose where to leave and how to get there. Only this initial
  -- transition must pass S. The caller may already be at a departure point.
  Departures : Test Home → Category.ob Home → Type ℓ
  Departures S a = Σ[ x ∈ D ] Σ[ p ∈ Home [ a , homeState (depart x) ] ] S p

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
  -- the given starting points matter here.
  CrossingPointReachability : Test Home → Type ℓ
  CrossingPointReachability S = (x : D) {z : Category.ob Home} →
    Home [ homeState (depart x) , z ] → From.Departures I arrive S z

  -- P selects the requests we promise to handle. Apply the modality
  -- to each answer separately so we can also express mere existence.
  module _ (F : ModalFamily) where
    open Modality (ModalFamily.modalityAt F {ℓ}) using (◯)

    -- For each request f passing P, require a crossing whose Away work
    -- passes Q. The modality determines what evidence the caller receives.
    ◯Crossability : Test Home → Test Away → Type ℓ
    ◯Crossability P Q = (x : D) {z : Category.ob Home}
      (f : Home [ homeState (depart x) , z ]) → P f → ◯ (Crossing Q (depart x) f)

  -- Supply a crossing for every selected request.
  Crossability = ◯Crossability identityFamily

-- A journey may already have the desired departure points as its
-- objects, as happens for the observation and realization spans.
module _ {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) where
  open From I (λ x → x) public
