{-
  Crossability lets us carry out a request made at Home
  by doing the work Away.

  The caller supplies a departure point and a transition at Home
  that passes the test P. We choose an arrival point and a bridge
  transition that does exactly what was requested at Home.
  The work done Away must pass the test Q.

  With Returnability (Towers.Return), the work Away has already
  happened. We may have to do some additional work Away before
  we can return Home and account for it.

  A crossing point generalizes the safe point of a straight
  implementation. At a safe point the two computations synchronize
  and we can switch in either direction. With separate crossing
  points for each direction, they may never synchronize at all.

  We may first have to reach a departure point. For instance, we
  may have to finish a database transaction before we can switch.
  Reachability P S lets us do so after any run at Home that
  passes P. Only the extra work must pass S.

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
  -- transition must pass S. We can already be at a departure point.
  -- Journey.Destinations takes an exact home state. Here we can
  -- advance from a to the home state of a designated crossing.
  Departures : Test Home → Category.ob Home → Type ℓ
  Departures S a = Σ[ x ∈ D ] Σ[ p ∈ Home [ a , homeState (depart x) ] ] S p

  -- P selects the runs after which we may ask to cross. S tests
  -- the extra work we do from the end of such a run to the crossing.
  Reachability : Test Home → Test Home → Type ℓ
  Reachability P S = ∀ {a z} (f : Home [ a , z ]) → P f → Departures S z

  -- A JIT may have to take over after any run of the interpreter
  -- from an initial state, including the empty run.
  -- A loader need only handle the empty run at an initial state.
  -- Use Reachability P S with P {a} f = initial a × noSlack Home f.
  -- The loader may still do extra work allowed by S. See FreshStart
  -- in Towers.Examples.Resumption for a loader that cannot serve as a JIT.
  ReachabilityFrom : (Category.ob Home → Type ℓ) → Test Home → Type ℓ
  ReachabilityFrom initial = Reachability (λ {a} _ → initial a)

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

  -- When switching back, keep the point where we last crossed.
  -- It witnesses that the run started in a represented state.
  fromDeparture : Test Home
  fromDeparture {a} _ = Σ[ x ∈ D ] homeState (depart x) ≡ a

  -- After any such run, reach a point where we can cross again.
  CrossingPointReachability = From.Reachability I arrive fromDeparture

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
