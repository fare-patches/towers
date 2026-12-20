{-
  If we ask to switch straight back, how much work can it take to
  reach a safe point away, and how much can change at home? A small
  recovery can have a large effect. We give each its own budget.

  Load a source state and ask the debugger to read it back. Finishing
  one machine instruction may commit a whole transaction. Conversely,
  observe the source state and ask to resume. Reloading registers may
  take many instructions without any source change.

  BoundedRoundtrip adds a test on the report to Skew.Roundtrip.
  BoundedRoundtrips asks for both directions independently.
  roundtripAfterPrefix also charges the work of reaching the starting
  witness. boundsEffectsCompose combines bounds on explanations across
  layers. It does not guarantee a reachable safe point. See
  Counterexamples.IdentityLayer and Skew.BoundedTrips.
-}
module Towers.Skew.BoundedRoundtrips where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Totality
open import Towers.Skew.Trip
open import Towers.Skew.Roundtrip
open import Towers.Skew.Lag using (identityLag)

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Q limits the change at home in A. S limits recovery away in C.
  BoundedRoundtripAt : TransitionCorrespondence I → Test A → Test C → R.ob → Type ℓ
  BoundedRoundtripAt rel Q S = RoundtripAt I (withReportTest I rel Q) S

  BoundedRoundtrip : TransitionCorrespondence I → Test A → Test C → Type ℓ
  BoundedRoundtrip rel Q S = Roundtrip I (withReportTest I rel Q) S

  -- A bound on the recovery alone says nothing about its meaning.
  BoundsEffects : TransitionCorrespondence I → Test C → Test A → Type ℓ
  BoundsEffects rel S Q = ∀ r o h d → rel r o h d → S d → Q h

  -- Ask report about the identity at r. The only concrete work left
  -- is recovery d, so bound applies directly after removing the identity.
  roundtripFromEffectBound : {rel : TransitionCorrespondence I} {Q : Test A} {S : Test C} →
    Trip I rel S → BoundsEffects rel S Q →
    BoundedRoundtrip rel Q S
  roundtripFromEffectBound {rel} {Q} {S} report bound r =
    let o , d , sd , h , e = roundtripFromTrip I {rel} {S} report r
    in o , d , sd , h , bound r o h d e sd , e

  -- p moves the original abstract state a to the one realized by r.
  -- join must accept p followed by the reported change h under test T.
  roundtripAfterPrefix :
    {rel : TransitionCorrespondence I} {P Q T : Test A} {S : Test C} →
    ComposableTests {C = A} P Q T →
    {a : Category.ob A} (start : DirectPrefix (realize I) P a) →
    BoundedRoundtrip rel Q S →
    Σ[ result ∈ BoundedRoundtripAt rel Q S (start .fst) ]
      let _ , p , _ = start
          _ , _ , _ , h , _ = result
      in T (p ⋆⟨ A ⟩ h)
  roundtripAfterPrefix join (r , p , sp) report with report r
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Each direction takes its home budget first. On the way back
  -- up we recover in C and report in A. Down exchanges the roles.
  BoundedRoundtrips : TransitionCorrespondence I →
    TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Test C → Test A → Type ℓ
  BoundedRoundtrips up down reportA recoverC reportC recoverA =
    BoundedRoundtrip I up reportA recoverC ×
    BoundedRoundtrip (reverseSkew I) down reportC recoverA

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- Both directions can immediately reuse the given representative.
  alignedBoundedRoundtrip : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    BoundedRoundtrip (aligned I) (alignedEffects I) P S
  alignedBoundedRoundtrip P S idsA idsC x = x , Category.id C , idsC ,
    Category.id A , idsA , V.O.id , Functor.F-id V.j , Functor.F-id V.φ

  -- An aligned implementation can also leave Away untouched.
  alignedStrongRoundtrip : (Q : Test A) → (∀ {x} → Q (Category.id A {x})) →
    StrongRoundtrip (aligned I) (alignedEffects I) Q
  alignedStrongRoundtrip Q ids =
    alignedBoundedRoundtrip Q (identityLag C) ids (refl , refl)

-- The middle effect includes both interface lags, even at zero work.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M)
         (hi : TransitionCorrespondence U)
         (lo : TransitionCorrespondence L)
         where
  private module B = Budgeted U L up down

  -- below turns the bound on f into one on m. addWork prepends the
  -- realization lag d. addLag appends the observation lag u. Only now
  -- can upper bound the abstract change h.
  boundsEffectsCompose :
    {S : Test C} {work subtotal overall : Test M} {Q : Test A} →
    ComposableTests {C = M} down work subtotal →
    ComposableTests {C = M} subtotal up overall →
    BoundsEffects U hi overall Q → BoundsEffects L lo S work →
    BoundsEffects B.composite (compositeEffects U L up down hi lo) S Q
  boundsEffectsCompose addWork addLag upper below
    (((r , s) , d) , sd) (((v , o) , u) , su) h f (m , q , p) sf =
    upper r o h _ p (addLag (d ⋆⟨ M ⟩ m) u
      (addWork d m sd (below s v m f q sf)) su)
