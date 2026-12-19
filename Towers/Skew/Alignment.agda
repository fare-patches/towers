{-
  Put the two simple lags in separate comma apexes. Switching sides
  starts at the representative already reached. The answer stores
  the recovery in the opposite apex, so no further lag is needed.
  Continuing on the same side is a different problem (Skew.Residual).
-}
module Towers.Skew.Alignment where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Observation.Base
open import Towers.Skew.Base
open import Towers.Skew.Prefix using (prefixed)
open import Towers.Skew.Forward
open import Towers.Skew.Discrepancy using (reverseSkew; BoundedReturn)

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

  commaAligned : SkewImplementation A C
  commaAligned .realize = prefixed I P
  commaAligned .observe = prefixed (converseSpan I) S

  -- Count the incoming abstract prefix and the outgoing concrete
  -- recovery exactly once, on opposite sides of the same morphism.
  commaEffects : EffectRelation commaAligned
  commaEffects (((a , x) , p) , _) (((c , y) , k) , _) h f =
    Σ[ g ∈ V.O [ x , y ] ]
      (p ⋆⟨ A ⟩ Functor.F-hom V.φ g ≡ h) ×
      (V.effect g ≡ f ⋆⟨ C ⟩ k)

  -- No work between switches. Reuse x and its identity morphism.
  -- The abstract effect is exactly the incoming prefix p.
  returnAtPrefix : (∀ {c} → S (Category.id C {c})) →
    ∀ r → BoundedReturn commaAligned commaEffects P (identityLag C) r
  returnAtPrefix ids (((a , x) , p) , sp) =
    (((V.concrete x , x) , Category.id C) , ids) ,
    Category.id C , (refl , refl) , p , sp , V.O.id ,
    (cong (λ u → p ⋆⟨ A ⟩ u) (Functor.F-id V.φ) ∙ Category.⋆IdR A p) ,
    (Functor.F-id V.j ∙ sym (Category.⋆IdL C (Category.id C)))

  observeComma : Observability I S →
    ForwardObservation commaAligned commaEffects (identityLag C)
  observeComma obs (((a , x) , p) , _) {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) , Category.id C , (refl , refl) ,
    (p ⋆⟨ A ⟩ Functor.F-hom V.φ g) , g , refl ,
    eq ∙ cong (λ u → u ⋆⟨ C ⟩ k) (sym (Category.⋆IdR C f))

  recoverObservation : (∀ {a} → P (Category.id A {a})) →
    ForwardObservation commaAligned commaEffects (identityLag C) →
    Observability I S
  recoverObservation ids report x {z} f
    with report (((V.φ ⟅ x ⟆ , x) , Category.id A) , ids) f
  ... | (((w , y) , k) , sk) , d , (p , q) , _ , g , _ , eq =
    let t , st , e = subst (λ (u : Σ[ b ∈ Category.ob C ] C [ z , b ]) →
          Σ[ t ∈ C [ u .fst , V.concrete y ] ]
            S t × (V.effect g ≡ ((f ⋆⟨ C ⟩ u .snd) ⋆⟨ C ⟩ t)))
          (λ i → p i , q i) (k , sk , eq)
    in y , g , t , st , e ∙ cong (λ u → u ⋆⟨ C ⟩ t) (Category.⋆IdR C f)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Test A) (S : Test C) where
  private skew = commaAligned I P S

  ExactSwitches : Type ℓ
  ExactSwitches =
    ForwardObservation skew (commaEffects I P S) (identityLag C) ×
    ForwardObservation (reverseSkew skew)
      (commaEffects (converseSpan I) S P) (identityLag A)

  switchBoth : ObservabilityAndRealizability I P S → ExactSwitches
  switchBoth (obs , real) =
    observeComma I P S obs , observeComma (converseSpan I) S P real

  recoverBoth : (∀ {a} → P (Category.id A {a})) →
    (∀ {c} → S (Category.id C {c})) →
    ExactSwitches → ObservabilityAndRealizability I P S
  recoverBoth idA idC (obs , real) =
    recoverObservation I P S idA obs ,
    recoverObservation (converseSpan I) S P idC real
