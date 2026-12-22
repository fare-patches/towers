{-
  Can we carry out a request made at Home by doing the work Away?
  We may care both about which requests we can handle and about
  how much work we have to do to handle them.

  Suppose Home is a bank ledger and Away is a database. A transfer
  on the ledger may require several database writes. We might promise
  to handle transfers between accounts at the same branch in at most
  one database transaction.

  The caller supplies a departure point and a transition at Home.
  P selects the requests we promise to handle. For each such request
  we choose an arrival point and a bridge transition. Its effect at
  Home must be exactly the request. Its effect Away must pass Q.

  What if we have already done some work at Home and now want
  to switch? SafePointReachability lets us advance to a point
  where we can leave. Only the extra work must pass the test S.
  We still need a separate explanation of the work already done.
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
  -- the given starting points matter here. Compare Skew.Totality.
  SafePointReachability : Test Home → Type ℓ
  SafePointReachability S = (x : D) {z : Category.ob Home} →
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
