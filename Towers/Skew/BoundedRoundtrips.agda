{-
  How far can a computation advance if we switch levels and
  immediately ask to switch back? We bound both the work needed
  to get back and the change we see on return. The implementation
  chooses a reachable safe point for the second switch.

  Realize a source state and ask the debugger to read it back.
  Finishing one machine instruction may commit a whole transaction.
  Conversely, observe the source state and ask to resume. Reloading
  registers may take many instructions without any source change.

  BoundedObservation starts with a realization. BoundedResumption
  starts with an observation. Exchanging the spans gives the second
  from the first. Time still goes forward, and neither direction
  assumes soundness. BoundedRoundtrips asks for both guarantees.

  In Skew.BoundedExcursions the caller fixes both safe points
  and supplies a transition between them. Here only the starting
  witness is given. The work of reaching it is charged separately
  by observeAfterPrefix.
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
open import Towers.Skew.ForwardObservation

open SkewImplementation

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewView I

  -- Starting at r, reach observation o by concrete work d passing S.
  -- Its abstract explanation h must pass Q and correspond to d by rel.
  BoundedObservationAt : TransitionCorrespondence I → Test A → Test C → R.ob → Type ℓ
  BoundedObservationAt rel Q S r =
    Σ[ o ∈ O.ob ] Σ[ d ∈ C [ R.concreteState r , O.concreteState o ] ] S d ×
    (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ] Q h × rel r o h d)

  -- The caller can start from any realization r. Q limits the
  -- abstract report and S the concrete work needed to observe.
  BoundedObservation : TransitionCorrespondence I → Test A → Test C → Type ℓ
  BoundedObservation rel Q S = ∀ r → BoundedObservationAt rel Q S r

  -- A bound on the recovery alone says nothing about its meaning.
  BoundsEffects : TransitionCorrespondence I → Test C → Test A → Type ℓ
  BoundsEffects rel S Q = ∀ r o h d → rel r o h d → S d → Q h

  -- Ask report about the identity at r. The only concrete work left
  -- is recovery d, so bound applies directly after removing the identity.
  observeFromEffectBound : {rel : TransitionCorrespondence I} {Q : Test A} {S : Test C} →
    ForwardObservation I rel S → BoundsEffects rel S Q →
    BoundedObservation rel Q S
  observeFromEffectBound {rel} report bound r with report r (Category.id C)
  ... | o , d , sd , h , q =
    let e = subst (rel r o h) (Category.⋆IdL C d) q
    in o , d , sd , h , bound r o h d e sd , e

  -- p moves the original abstract state a to the one realized by r.
  -- join must accept p followed by the reported change h under test T.
  observeAfterPrefix :
    {rel : TransitionCorrespondence I} {P Q T : Test A} {S : Test C} →
    ComposableTests {C = A} P Q T →
    {a : Category.ob A} (start : DirectPrefix (realize I) P a) →
    BoundedObservation rel Q S →
    Σ[ result ∈ BoundedObservationAt rel Q S (start .fst) ]
      let _ , p , _ = start
          _ , _ , _ , h , _ = result
      in T (p ⋆⟨ A ⟩ h)
  observeAfterPrefix join (r , p , sp) report with report r
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Start from any observation o. P limits the advance in A and
  -- T the work in C that implements it. Keep A before C in the API.
  BoundedResumption : TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Type ℓ
  BoundedResumption down P T = BoundedObservation (reverseSkew I) down T P

  -- Read each pair of tests in the order A, C. Going up reports
  -- in A after recovery in C. Going down reverses those roles.
  BoundedRoundtrips : TransitionCorrespondence I →
    TransitionCorrespondence (reverseSkew I) →
    Test A → Test C → Test A → Test C → Type ℓ
  BoundedRoundtrips up down reportA recoverC recoverA reportC =
    BoundedObservation I up reportA recoverC ×
    BoundedResumption down recoverA reportC

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- Both directions can immediately reuse the given representative.
  alignedBoundedObservation : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    BoundedObservation (aligned I) (alignedEffects I) P S
  alignedBoundedObservation P S idsA idsC x = x , Category.id C , idsC ,
    Category.id A , idsA , V.O.id , Functor.F-id V.j , Functor.F-id V.φ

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
