{-
  A round trip starts at a supplied witness. The concrete delay and
  the abstract advance have separate budgets. A caller starting before
  the witness must also account for its initial lag.
-}
module Towers.Skew.Discrepancy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Budget using (module Budgeted)
open import Towers.Skew.Totality
open import Towers.Skew.Forward

open SkewImplementation

-- Exchanging the spans exchanges the two kinds of round trip.
reverseSkew : ∀ {ℓ} {A C : Computation {ℓ}} →
  SkewImplementation A C → SkewImplementation C A
reverseSkew I .realize = observe I
reverseSkew I .observe = realize I

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)

  BoundedReturn : EffectRelation I → Test A → Test C → R.O.ob → Type ℓ
  BoundedReturn rel Q S r =
    Σ[ o ∈ O.O.ob ] Σ[ d ∈ C [ R.concrete r , O.φ ⟅ o ⟆ ] ] S d ×
    (Σ[ h ∈ A [ R.φ ⟅ r ⟆ , O.concrete o ] ] Q h × rel r o h d)

  -- A bound on the recovery alone says nothing about its meaning.
  BoundsEffects : EffectRelation I → Test C → Test A → Type ℓ
  BoundsEffects rel S Q = ∀ r o h d → rel r o h d → S d → Q h

  boundedReturn : {rel : EffectRelation I} {Q : Test A} {S : Test C} →
    ForwardObservation I rel S → BoundsEffects rel S Q →
    ∀ r → BoundedReturn rel Q S r
  boundedReturn {rel} report bound r with report r (Category.id C)
  ... | o , d , sd , h , q =
    let e = subst (rel r o h) (Category.⋆IdL C d) q
    in o , d , sd , h , bound r o h d e sd , e

  forwardTrip : {rel : EffectRelation I} {P Q T : Test A} {S : Test C} →
    ComposableTests {C = A} P Q T →
    {a : Category.ob A} (start : DirectPrefix (realize I) P a) →
    (∀ r → BoundedReturn rel Q S r) →
    Σ[ result ∈ BoundedReturn rel Q S (start .fst) ]
      T (start .snd .fst ⋆⟨ A ⟩ result .snd .snd .snd .fst)
  forwardTrip join (r , p , sp) report with report r
  ... | result@(_ , _ , _ , h , sh , _) = result , join p h sp sh

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  private module V = View I

  -- Both directions can immediately reuse the given representative.
  alignedReturn : (P : Test A) (S : Test C) →
    (∀ {a} → P (Category.id A {a})) → (∀ {c} → S (Category.id C {c})) →
    ∀ x → BoundedReturn (aligned I) (alignedEffects I) P S x
  alignedReturn P S idsA idsC x = x , Category.id C , idsC ,
    Category.id A , idsA , V.O.id , Functor.F-id V.φ , Functor.F-id V.j

-- The middle effect includes both interface lags, even at zero work.
module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (up down : Test M) (hi : EffectRelation U) (lo : EffectRelation L)
         where
  private module B = Budgeted U L up down

  boundsCompose : {S : Test C} {work subtotal overall : Test M} {Q : Test A} →
    ComposableTests {C = M} down work subtotal →
    ComposableTests {C = M} subtotal up overall →
    BoundsEffects U hi overall Q → BoundsEffects L lo S work →
    BoundsEffects B.composite (compositeEffects U L up down hi lo) S Q
  boundsCompose addWork addLag upper below
    (((r , s) , d) , sd) (((v , o) , u) , su) h f (m , q , p) sf =
    upper r o h _ p (addLag (d ⋆⟨ M ⟩ m) u
      (addWork d m sd (below s v m f q sf)) su)
