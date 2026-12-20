{-
  Can we switch levels exactly even if we need extra work to reach
  a safe point? Yes, if we record that work in the answer. We prove
  this for observation and realization, and recover the original
  guarantees when both budgets allow identity transitions.

  A debugger can describe a machine stopped just before a store
  by saying “finish the store, then read this slot”. The description
  starts exactly where the machine stopped. Reading the value still
  requires the store.

  We attach a prefix to each direction of one span by comma
  composition. Each switch starts where the incoming prefix ended
  and stores its recovery in the outgoing witness. Continuing on
  the same side may instead require a residual (Skew.Residual).
-}
module Towers.Skew.ExactSwitching where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Observation.Base
open import Towers.Skew.Base
open import Towers.Skew.LagAbsorption using (absorbLag; withIdentityPrefix)
open import Towers.Skew.ForwardObservation
open import Towers.Skew.ReturnBounds using (BoundedReturn)

open SkewImplementation

-- The endpoint path is part of the witness. When objects do not form
-- a set, distinct paths can identify f with the identity, so this test
-- need not be a proposition.
identityLag : ∀ {ℓ} (C : Computation {ℓ}) → Test C
identityLag C {x} {y} f =
  Σ[ p ∈ y ≡ x ] PathP (λ i → C [ x , p i ]) f (Category.id C)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Test A) (S : Test C) where
  private module V = View I

  -- P tests the advance in A on the way down. S tests the advance
  -- in C on the way up. Each remains attached to its own witness.
  absorbBothLags : SkewImplementation A C
  absorbBothLags .realize = absorbLag I P
  absorbBothLags .observe = absorbLag (converseSpan I) S

  -- Count the incoming abstract prefix and the outgoing concrete
  -- recovery exactly once, on opposite sides of the same morphism.
  effectsWithLags : TransitionCorrespondence absorbBothLags
  effectsWithLags (((a , x) , p) , _) (((c , y) , k) , _) h f =
    Σ[ g ∈ V.O [ x , y ] ]
      (p ⋆⟨ A ⟩ Functor.F-hom V.φ g ≡ h) ×
      (V.effect g ≡ f ⋆⟨ C ⟩ k)

  -- No work between switches. Reuse x and its identity morphism.
  -- The abstract effect is exactly the incoming prefix p.
  reportIncomingLag : (∀ {c} → S (Category.id C {c})) →
    ∀ r → BoundedReturn absorbBothLags effectsWithLags P (identityLag C) r
  reportIncomingLag ids (((a , x) , p) , sp) =
    withIdentityPrefix (converseSpan I) S ids x ,
    Category.id C , (refl , refl) , p , sp , V.O.id ,
    (cong (λ u → p ⋆⟨ A ⟩ u) (Functor.F-id V.φ) ∙ Category.⋆IdR A p) ,
    (Functor.F-id V.j ∙ sym (Category.⋆IdL C (Category.id C)))

  -- obs supplies k after f. Put k inside the new observation at z.
  -- The extra transition required outside that observation is now
  -- the identity. The report still includes the incoming prefix p.
  storeRecovery : Observability I S →
    ForwardObservation absorbBothLags effectsWithLags (identityLag C)
  storeRecovery obs (((a , x) , p) , _) {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) , Category.id C , (refl , refl) ,
    (p ⋆⟨ A ⟩ Functor.F-hom V.φ g) , g , refl ,
    eq ∙ cong (λ u → u ⋆⟨ C ⟩ k) (sym (Category.⋆IdR C f))

  -- Start with an empty abstract prefix. The external recovery d
  -- is an identity up to the paths p and q. Use them to move the
  -- stored recovery k back to z, keeping its budget evidence.
  recoverObservation : (∀ {a} → P (Category.id A {a})) →
    ForwardObservation absorbBothLags effectsWithLags (identityLag C) →
    Observability I S
  recoverObservation ids report x {z} f
    with report (withIdentityPrefix I P ids x) f
  ... | (((w , y) , k) , sk) , d , (p , q) , _ , g , _ , eq =
    let t , st , e = subst (λ (u : Σ[ b ∈ Category.ob C ] C [ z , b ]) →
          Σ[ t ∈ C [ u .fst , V.concrete y ] ]
            S t × (V.effect g ≡ ((f ⋆⟨ C ⟩ u .snd) ⋆⟨ C ⟩ t)))
          (λ i → p i , q i) (k , sk , eq)
    in y , g , t , st , e ∙ cong (λ u → u ⋆⟨ C ⟩ t) (Category.⋆IdR C f)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Test A) (S : Test C) where
  private skew = absorbBothLags I P S

  -- Exact here concerns the external recovery in either direction.
  -- The stored prefixes may still advance both computations.
  ExactSwitches : Type ℓ
  ExactSwitches =
    ForwardObservation skew (effectsWithLags I P S) (identityLag C) ×
    ForwardObservation (reverseSkew skew)
      (effectsWithLags (converseSpan I) S P) (identityLag A)

  storeBothRecoveries : ObservabilityAndRealizability I P S → ExactSwitches
  storeBothRecoveries (obs , real) =
    storeRecovery I P S obs , storeRecovery (converseSpan I) S P real

  recoverBothDirections : (∀ {a} → P (Category.id A {a})) →
    (∀ {c} → S (Category.id C {c})) →
    ExactSwitches → ObservabilityAndRealizability I P S
  recoverBothDirections idA idC (obs , real) =
    recoverObservation I P S idA obs ,
    recoverObservation (converseSpan I) S P idC real
