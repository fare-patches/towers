{-
  A debugger requests one source statement. Must the machine stop
  exactly there, or may it finish some bookkeeping before it stops?

  In both cases the request f is a transition Away. The bridge
  transition g tells us what to do at Home. For realization, Away
  is the source and Home is the machine. For observation we swap them.

  Crossing accounts for f itself. Trip accounts for f followed by
  a permitted continuation. The distinction matters even when the
  continuation leaves the state unchanged, as printing a line might.
-}
module Towers.Crossability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Modalities.Family using (ModalFamily; identityFamily)
open import Cubical.Modalities.Modality using (Modality)
open import Towers.Journey
open import Towers.Test

-- A return point names a state of the bridge. We need no separate
-- transition structure on the points, since the bridge supplies it.
module To {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
          {R : Type ℓ} (arrive : R → Journey.B.ob I) where
  open Journey I

  -- Choose an arrival y above the requested destination z. Reaching z
  -- is insufficient by itself. The projection of g must be f, and
  -- its effect at home must pass Q.
  Crossing : Test Home → (x : B.ob) {z : Category.ob Away} →
    Away [ awayState x , z ] → Type ℓ
  Crossing Q x {z} f =
    Σ[ y ∈ R ] Σ[ g ∈ B [ x , arrive y ] ] Q (homeTransition g) ×
      (Σ[ p ∈ awayState (arrive y) ≡ z ] PathP (λ i → Away [ awayState x , p i ])
        (awayTransition g) f)

  -- From z, choose a return point and a simple transition to it.
  Recovery : Test Away → Category.ob Away → Type ℓ
  Recovery S z = Σ[ y ∈ R ] Σ[ k ∈ Away [ z , awayState (arrive y) ] ] S k

  -- We left at x and took f. The bridge transition g must account
  -- for f followed by the recovery k. The result at home is homeTransition g.
  Trip : Test Away → (x : B.ob) {z : Category.ob Away} →
    Away [ awayState x , z ] → Type ℓ
  Trip S x {z} f =
    Σ[ y ∈ R ] Σ[ g ∈ B [ x , arrive y ] ] Σ[ k ∈ Away [ z , awayState (arrive y) ] ]
      S k × (awayTransition g ≡ (f ⋆⟨ Away ⟩ k))

  -- We must be able to return after any transition starting at x.
  ReturnabilityFrom : Test Away → B.ob → Type ℓ
  ReturnabilityFrom S x =
    {z : Category.ob Away} (f : Away [ awayState x , z ]) → Trip S x f

module Between {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away)
               {D R : Type ℓ} (depart : D → Journey.B.ob I) (arrive : R → Journey.B.ob I) where
  open Journey I
  open To I arrive public

  -- P selects the requests we promise to handle. Apply the modality
  -- to each answer separately so we can also express mere existence.
  module _ (F : ModalFamily) where
    open Modality (ModalFamily.modalityAt F {ℓ}) using (◯)

    ◯Crossability : Test Away → Test Home → Type ℓ
    ◯Crossability P Q = (x : D) {z : Category.ob Away}
      (f : Away [ awayState (depart x) , z ]) → P f → ◯ (Crossing Q (depart x) f)

  -- Supply a crossing for every selected request.
  Crossability = ◯Crossability identityFamily

  -- The caller may choose any of the designated departure points.
  Returnability : Test Away → Type ℓ
  Returnability S = (x : D) → ReturnabilityFrom S (depart x)

  -- Can we reach a return point, even if we cannot explain the trip?
  SafePointReachability : Test Away → Type ℓ
  SafePointReachability S = (x : D) {z : Category.ob Away} →
    Away [ awayState (depart x) , z ] → Recovery S z

-- In a simple implementation we may leave and return at any bridge state.
module Simple {ℓ} {Home Away : Computation {ℓ}} (I : Journey Home Away) =
  Between I (λ x → x) (λ y → y)

open Simple public
