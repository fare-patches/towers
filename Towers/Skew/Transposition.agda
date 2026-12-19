{-
  Hom formulation of an adjunction up to a simple forward transition.
  Fix an observation o and a destination representative r. Realization
  translates an abstract transition to a concrete transition. Interpretation
  can finish later, at T r. Both round trips must reproduce the entire
  input effect followed by the corresponding leg of the same advance.

  This is an additional property. The advance must be natural in r,
  independent of the input transition. No unit for comma composition is assumed.
  On graphs with the identity advance this recovers O ⊣ R.
-}
module Towers.Skew.Transposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Realization

open SkewImplementation
open TransitionRealization

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module R = View (realize I)
    module O = View (observe I)
    module A = Category A
    module C = Category C

    -- Keep the same witnesses. Exchange abstract and concrete effects.
    interpreting : Functor R.O R.O → SkewImplementation C A
    interpreting T .observe = S.converseSpan (observe I)
    interpreting T .realize = S.span R.O R.j (R.φ ∘F T)

  TransitionInterpretation : Functor R.O R.O → Type ℓ
  TransitionInterpretation T = TransitionRealization (interpreting T)

  record AdjunctionUpToSimple (P : Test A) (S : Test C)
      (T : Functor R.O R.O) (advance : NatTrans (𝟙⟨ R.O ⟩) T) : Type ℓ where
    no-eta-equality
    field
      down : TransitionRealization I
      up : TransitionInterpretation T
      abstractSimple : ∀ r → P (Functor.F-hom R.φ (advance ⟦ r ⟧))
      concreteSimple : ∀ r → S (R.effect (advance ⟦ r ⟧))

    interpretTransition : ∀ o r → C [ O.φ ⟅ o ⟆ , R.concrete r ] →
      A [ O.concrete o , R.φ ⟅ T ⟅ r ⟆ ⟆ ]
    interpretTransition = up .realizeTransition

    field
      abstractRoundTrip : ∀ o r h →
        interpretTransition o r (down .realizeTransition o r h)
          ≡ h A.⋆ Functor.F-hom R.φ (advance ⟦ r ⟧)
      concreteRoundTrip : ∀ o r f →
        down .realizeTransition o (T ⟅ r ⟆) (interpretTransition o r f)
          ≡ f C.⋆ R.effect (advance ⟦ r ⟧)

  open AdjunctionUpToSimple

  -- Removing a zero lag uses only functoriality and the identity laws.
  exactTransposition : {P : Test A} {S : Test C} →
    AdjunctionUpToSimple P S (𝟙⟨ R.O ⟩) (idTrans (𝟙⟨ R.O ⟩)) →
    ∀ o r → Iso (A [ O.concrete o , R.φ ⟅ r ⟆ ])
                (C [ O.φ ⟅ o ⟆ , R.concrete r ])
  exactTransposition adj o r = iso
    (adj .down .realizeTransition o r) (interpretTransition adj o r)
    (λ f → adj .concreteRoundTrip o r f ∙
      cong (C._⋆_ f) (Functor.F-id R.j) ∙ C.⋆IdR f)
    (λ h → adj .abstractRoundTrip o r h ∙
      cong (A._⋆_ h) (Functor.F-id R.φ) ∙ A.⋆IdR h)
