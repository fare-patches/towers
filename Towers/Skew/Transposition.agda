{-
  Translating a transition and translating it back must recover the
  original transition followed by a prescribed advance. The advance
  depends on the destination representative r alone.

  For example, resuming a program may set a flag. The recovered run
  must still account for every event before that flag is set.

  This is the hom formulation of an adjunction up to a simple advance.
  On graphs with identity advance it recovers O ⊣ R.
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
open import Towers.Skew.Excursion

open SkewImplementation
open ExcursionThroughAbstract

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
  TransitionInterpretation T = ExcursionThroughAbstract (interpreting T)

  record AdjunctionUpToSimple (P : Test A) (S : Test C)
      (T : Functor R.O R.O) (advance : NatTrans (𝟙⟨ R.O ⟩) T) : Type ℓ where
    no-eta-equality
    field
      down : ExcursionThroughAbstract I
      up : TransitionInterpretation T
      abstractSimple : ∀ r → P (Functor.F-hom R.φ (advance ⟦ r ⟧))
      concreteSimple : ∀ r → S (R.effect (advance ⟦ r ⟧))

    interpretTransition : ∀ o r → C [ O.φ ⟅ o ⟆ , R.concrete r ] →
      A [ O.concrete o , R.φ ⟅ T ⟅ r ⟆ ⟆ ]
    interpretTransition = up .realizeTransition

    field
      -- Realize the source transition h from observation o to
      -- realization r, then interpret the run up to T r.
      abstractRoundtripRecovery : ∀ o r h →
        interpretTransition o r (down .realizeTransition o r h)
          ≡ h A.⋆ Functor.F-hom R.φ (advance ⟦ r ⟧)
      -- Interpret the machine run f first, then realize the result
      -- directly to T r. The same advance accounts for both recoveries.
      concreteRoundtripRecovery : ∀ o r f →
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
    (λ f → adj .concreteRoundtripRecovery o r f ∙
      cong (C._⋆_ f) (Functor.F-id R.j) ∙ C.⋆IdR f)
    (λ h → adj .abstractRoundtripRecovery o r h ∙
      cong (A._⋆_ h) (Functor.F-id R.φ) ∙ A.⋆IdR h)
