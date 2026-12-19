{-
  A prefix may be stored with the answer or inside the comma apex.
  In the first presentation the target is identified with the input
  leg of a witness. In the second the source is identified with the
  requested state. Both retain the transition and its test evidence.
-}
module Towers.Skew.Prefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Test
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Structural using (SplitTotal; SplitSurjective)
open import Towers.Observation.Base using (Observability)
open import Towers.Completeness.Base using (Realization)
open import Towers.Skew.Base
open import Towers.Skew.Budget using (withLag)
open import Towers.Skew.Totality

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test A) where
  prefixed : Implementation A C
  prefixed = withLag (idImpl A) I S

  private
    open View I
    module P = View prefixed
    open Iso

    step : Category.ob A → Category.ob A → Type ℓ
    step a b = Σ[ f ∈ A [ a , b ] ] S f

    module _ (a : Category.ob A) where
      direct = Σ[ x ∈ O.ob ] step a (φ ⟅ x ⟆)

      target : Iso (AfterPrefix I S a) direct
      target .fun (b , f , sf , x , p) = x , subst (step a) (sym p) (f , sf)
      target .inv (x , f , sf) = φ ⟅ x ⟆ , f , sf , x , refl
      target .sec (x , d) i = x , substRefl {B = step a} d i
      target .ret (b , f , sf , x , p) i =
        let d = subst-filler (step a) (sym p) (f , sf) (~ i)
        in p i , d .fst , d .snd , x , λ j → p (i ∧ j)

      source : Iso (fiber (Functor.F-ob P.φ) a) direct
      source .fun ((((b , x) , f) , sf) , p) =
        x , subst (λ z → step z (φ ⟅ x ⟆)) p (f , sf)
      source .inv (x , f , sf) = (((a , x) , f) , sf) , refl
      source .sec (x , d) i =
        x , substRefl {B = λ z → step z (φ ⟅ x ⟆)} d i
      source .ret ((((b , x) , f) , sf) , p) i =
        let d = subst-filler (λ z → step z (φ ⟅ x ⟆)) p (f , sf) (~ i)
        in (((p (~ i) , x) , d .fst) , d .snd) , λ j → p (~ i ∨ j)

  totalAfterEquiv : TotalAfter I S ≃ SplitTotal prefixed
  totalAfterEquiv = equivΠCod λ a →
    isoToEquiv (compIso (target a) (invIso (source a)))

-- Read both spans in the implementation direction A → C.
module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation

  realizationEquiv : (S : Test A) →
    TotalRealization I S ≃ SplitTotal (prefixed (realize I) S)
  realizationEquiv = totalAfterEquiv (realize I)

  observationEquiv : (S : Test C) →
    TotalObservation I S ≃
    SplitSurjective (converseSpan (prefixed (observe I) S))
  observationEquiv = totalAfterEquiv (observe I)

-- For effects, start at the actual observation. Starting with a
-- nonidentity lag could already commit us to a different branch.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (S : Test C) (ids : ∀ {c} → S (Category.id C {c})) where
  private
    P = prefixed (converseSpan I) S
    module V = View I
    module C = Category C

  exactPoint : V.O.ob → View.O.ob P
  exactPoint x = (((V.concrete x , x) , C.id) , ids)

  CompleteFromObservations : Type ℓ
  CompleteFromObservations = (x : V.O.ob) {z : C.ob}
    (f : C [ V.concrete x , z ]) →
    Realization P (λ _ → Unit* {ℓ}) (exactPoint x) f

  observable→completeFromObservations :
    Observability I S → CompleteFromObservations
  observable→completeFromObservations obs x {z} f with obs x f
  ... | y , g , k , sk , eq =
    (((z , y) , k) , sk) ,
    ((f , g) , C.⋆IdL (V.effect g) ∙ eq) , tt* , refl , refl

  completeFromObservations→observable :
    CompleteFromObservations → Observability I S
  completeFromObservations→observable complete x {z} f with complete x f
  ... | (((w , y) , k) , sk) , ((h , g) , square) , _ , p , q =
    y , g , subst (λ (a : Σ[ b ∈ C.ob ] C [ V.concrete x , b ]) →
      Σ[ d ∈ C [ a .fst , V.concrete y ] ]
        S d × (V.effect g ≡ a .snd C.⋆ d))
      (λ i → p i , q i) (k , sk , sym (C.⋆IdL (V.effect g)) ∙ square)
