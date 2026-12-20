{-
  If we realize an abstract state and immediately ask to observe it,
  how far can the computation advance in the meantime? We bound the
  concrete work and the abstract change separately. We also show how
  to include any abstract work needed to reach the initial realization.

  One machine instruction might commit an entire transaction. A bound
  of one instruction alone tells us little about how many abstract
  updates the observer may report.

  For the other direction, Skew.Resumption applies BoundedReturn
  to reverseSkew I. Both transitions still go forward. This exchange
  of roles makes no assumption about soundness of the reversed spans.

  BoundsEffects supplies the missing implication for every related
  pair of transitions. Across two layers the upper bound must cover
  the middle transition together with both interface lags.
-}
module Towers.Skew.ReturnBounds where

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
  BoundedReturn : TransitionCorrespondence I → Test A → Test C → R.ob → Type ℓ
  BoundedReturn rel Q S r =
    Σ[ o ∈ O.ob ] Σ[ d ∈ C [ R.concreteState r , O.concreteState o ] ] S d ×
    (Σ[ h ∈ A [ R.abstractState r , O.abstractState o ] ] Q h × rel r o h d)

  -- A bound on the recovery alone says nothing about its meaning.
  BoundsEffects : TransitionCorrespondence I → Test C → Test A → Type ℓ
  BoundsEffects rel S Q = ∀ r o h d → rel r o h d → S d → Q h

  -- Ask report about the identity at r. The only concrete work left
  -- is recovery d, so bound applies directly after removing the identity.
  boundedReturn : {rel : TransitionCorrespondence I} {Q : Test A} {S : Test C} →
    ForwardObservation I rel S → BoundsEffects rel S Q →
    ∀ r → BoundedReturn rel Q S r
  boundedReturn {rel} report bound r with report r (Category.id C)
  ... | o , d , sd , h , q =
    let e = subst (rel r o h) (Category.⋆IdL C d) q
    in o , d , sd , h , bound r o h d e sd , e

  -- p moves the original abstract state a to the one realized by r.
  -- join must accept p followed by the reported change h under test T.
  returnAfterPrefix :
    {rel : TransitionCorrespondence I} {P Q T : Test A} {S : Test C} →
    ComposableTests {C = A} P Q T →
    {a : Category.ob A} (start : DirectPrefix (realize I) P a) →
    (∀ r → BoundedReturn rel Q S r) →
    Σ[ result ∈ BoundedReturn rel Q S (start .fst) ]
      let _ , p , _ = start
          _ , _ , _ , h , _ = result
      in T (p ⋆⟨ A ⟩ h)
  returnAfterPrefix join (r , p , sp) report with report r
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- Both directions can immediately reuse the given representative.
  alignedReturn : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    ∀ x → BoundedReturn (aligned I) (alignedEffects I) P S x
  alignedReturn P S idsA idsC x = x , Category.id C , idsC ,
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
