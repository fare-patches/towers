{-
  For an aligned implementation, derive both translations from
  the span. Fix two safe point witnesses. Ordinary interpretability
  lets us read every concrete transition between them as an abstract
  one. Interpretability of the reversed span lets us go back.

  Experimental. The computational motivation remains insufficient.
  Open question. When does interpretability of a span in both directions
  give a bisimulation? What coverage of destination states would we
  need?

  Suppose two changes of witnesses differ by a bookkeeping bit
  that neither computation sees. We need never choose the bit.
  Either change gives the same translation in both directions.
  See Counterexamples.Confusion.

  We prove that translating there and back recovers the original
  transition. We can also append a prescribed advance at the
  destination if it respects changes of witness and both budgets.
  Neither result requires unique lifts or coverage of every state.

  Given weak interpretability, ordinary interpretability amounts
  to having an excursion that preserves identities. Check only
  what happens when we switch straight back at the same witness.
  Excursion.before then fixes the answer on every lift.

  This constructs AdjunctionUpToSimple when we have both directions
  and the prescribed advance. Descent.computes ties the translation
  to the span. On every witness transition, translating one projection
  gives the other.
-}
module Towers.Experiments.Adjunction.AlignedAdjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Cubical.Categories.Span.Descent using (module Descent; factor→locallyLeftUnique)
open import Towers.Implementation
open import Towers.Test
open import Towers.Interpretability using (WeakInterpretability; Interpretability; FaithfulInterpretability; faithful→ordinary)
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Adjunction.Excursion
open import Towers.Experiments.Adjunction.Base

open Functor
open Excursion
open AdjunctionUpToSimple

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I
  private module A = Category A

  -- How much must we check for an independently supplied excursion?
  -- At each witness x, switching straight back through that very
  -- witness must translate doing nothing to doing nothing.
  PreservesIdentities : ExcursionThroughConcrete (aligned I) → Type ℓ
  PreservesIdentities E = ∀ x → E .takeHome x x (Category.id C) ≡ A.id

  -- Move the switch past g using Excursion.before. All that remains
  -- to translate is the identity at the destination.
  respectsSpanFromIdentities : (E : ExcursionThroughConcrete (aligned I)) →
    PreservesIdentities E → ∀ {x y} (g : B [ x , y ]) →
    E .takeHome x y (concreteTransition g) ≡ abstractTransition g
  respectsSpanFromIdentities E ids {x} {y} g =
    cong (E .takeHome x y) (sym (Category.⋆IdR C _)) ∙
    E .before g y (Category.id C) ∙
    cong (A._⋆_ (abstractTransition g)) (ids y) ∙ A.⋆IdR _

  -- Conversely, weak interpretability supplies existence. Since E
  -- respects each lift, any two lifts over the same input agree.
  interpretabilityFromExcursion : WeakInterpretability I →
    (E : ExcursionThroughConcrete (aligned I)) → PreservesIdentities E →
    Interpretability I
  interpretabilityFromExcursion full E ids =
    full , factor→locallyLeftUnique I (λ {x} {y} → E .takeHome x y)
      (respectsSpanFromIdentities E ids)

  module _ (read : Interpretability I) where
    private module U = Descent I (read .fst) (read .snd)

    -- Moving a switch appends or prepends a known witness transition.
    -- Interpret the composite in pieces, then use computes on that piece.
    observationFromInterpretability : ExcursionThroughConcrete (aligned I)
    observationFromInterpretability .takeHome x y = U.descendHom {x} {y}
    observationFromInterpretability .before {x} {y} g z f =
      F-seq U.descend {x} {y} {z} (concreteTransition g) f ∙
      cong (A._⋆ U.descendHom {y} {z} f) (U.computes g)
    observationFromInterpretability .after x {y} {z} g f =
      F-seq U.descend {x} {y} {z} f (concreteTransition g) ∙
      cong (U.descendHom {x} {y} f A.⋆_) (U.computes g)

    -- A round trip alone could hide two compensating errors.
    -- This one-way check ties the translation to the span itself.
    -- Apply it to the reversed span to check realization.
    respectsSpan : ∀ {x y} (g : B [ x , y ]) →
      observationFromInterpretability .takeHome x y (concreteTransition g)
        ≡ abstractTransition g
    respectsSpan = U.computes

    -- Every translation that passes this check gives the same answer.
    uniqueTranslation : ∀ x y
      (translate : C [ concreteState x , concreteState y ] →
                   A [ abstractState x , abstractState y ]) →
      ((g : B [ x , y ]) → translate (concreteTransition g) ≡ abstractTransition g) →
      translate ≡ observationFromInterpretability .takeHome x y
    uniqueTranslation x y = U.unique {x} {y}

    preservesIdentities : PreservesIdentities observationFromInterpretability
    preservesIdentities x = F-id U.descend {x}

    -- Thus checking only these immediate returns suffices to rule
    -- out any alternative translation of longer transitions.
    uniqueFromIdentities : (E : ExcursionThroughConcrete (aligned I)) →
      PreservesIdentities E → ∀ x y →
      E .takeHome x y ≡ observationFromInterpretability .takeHome x y
    uniqueFromIdentities E ids x y =
      uniqueTranslation x y (E .takeHome x y) (respectsSpanFromIdentities E ids)

    -- To prove an equality we may use any lift g of f. Translating
    -- back reads the other projection of that very same g.
    recoverConcrete : (write : Interpretability (converseSpan I)) →
      ∀ x y (f : C [ concreteState x , concreteState y ]) →
      Descent.descendHom (converseSpan I) (write .fst) (write .snd)
        {x} {y} (U.descendHom {x} {y} f) ≡ f
    recoverConcrete write x y f =
      PT.rec (Category.isSetHom C _ _)
        (λ { (g , p) → cong (D.descendHom {x} {y})
          (cong (U.descendHom {x} {y}) (sym p) ∙ U.computes g) ∙ D.computes g ∙ p })
        (read .fst x y f)
      where module D = Descent (converseSpan I) (write .fst) (write .snd)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open Implementation I
  private module A = Category A

  -- At fixed safe points the two computations distinguish exactly
  -- the same transitions. No choice of lifts or slack budgets here.
  interpretedTransitionsIso : Interpretability I → Interpretability (converseSpan I) →
    ∀ x y → Iso (A [ abstractState x , abstractState y ])
                (C [ concreteState x , concreteState y ])
  interpretedTransitionsIso read write x y = iso
    (observationFromInterpretability (converseSpan I) write .takeHome x y)
    (observationFromInterpretability I read .takeHome x y)
    (recoverConcrete I read write x y)
    (recoverConcrete (converseSpan I) write read x y)

  -- Exchange the legs. The same switches now realize a transition.
  realizationFromInterpretability : Interpretability (converseSpan I) →
    ExcursionThroughAbstract (aligned I)
  realizationFromInterpretability write .takeHome =
    observationFromInterpretability (converseSpan I) write .takeHome
  realizationFromInterpretability write .before =
    observationFromInterpretability (converseSpan I) write .before
  realizationFromInterpretability write .after =
    observationFromInterpretability (converseSpan I) write .after

  module _ (read : Interpretability I)
           (T : Functor B B) (δ : NatTrans (𝟙⟨ B ⟩) T) where
    private
      obs = observationFromInterpretability I read
      step : ∀ y → A [ abstractState y , abstractState (T ⟅ y ⟆) ]
      step y = abstractTransition (δ ⟦ y ⟧)

    -- Interpret the actual work, then append the prescribed advance.
    interpretationWithAdvance : TransitionInterpretation (aligned I) T
    interpretationWithAdvance .takeHome x y f = obs .takeHome x y f A.⋆ step y
    interpretationWithAdvance .before g z f =
      cong (A._⋆ step z) (obs .before g z f) ∙ A.⋆Assoc _ _ _
    interpretationWithAdvance .after x {y} {z} g f =
      cong (A._⋆ step z) (obs .after x g f) ∙ A.⋆Assoc _ _ _ ∙
      cong (A._⋆_ (obs .takeHome x y f))
        (sym (F-seq abstractLeg g _) ∙ cong abstractTransition (δ .NatTrans.N-hom g)
         ∙ F-seq abstractLeg _ _) ∙ sym (A.⋆Assoc _ _ _)

    -- The only extra work that the derived interpretation can
    -- report is the specified advance at the destination.
    respectsSpanWithAdvance : ∀ {x y} (g : B [ x , y ]) →
      interpretationWithAdvance .takeHome x y (concreteTransition g)
        ≡ abstractTransition g A.⋆ step y
    respectsSpanWithAdvance {y = y} g =
      cong (A._⋆ step y) (respectsSpan I read g)

    module _ (write : Interpretability (converseSpan I)) (P : Test A) (S : Test C)
             (p : ∀ r → P (abstractTransition (δ ⟦ r ⟧)))
             (s : ∀ r → S (concreteTransition (δ ⟦ r ⟧))) where
      private realizeHere = realizationFromInterpretability write

      adjunctionFromInterpretability : AdjunctionUpToSimple (aligned I) P S T δ
      adjunctionFromInterpretability .down = realizeHere
      adjunctionFromInterpretability .up = interpretationWithAdvance
      adjunctionFromInterpretability .abstractSimple = p
      adjunctionFromInterpretability .concreteSimple = s
      adjunctionFromInterpretability .abstractRoundtrip x y h =
        cong (A._⋆ step y) (recoverConcrete (converseSpan I) write read x y h)
      adjunctionFromInterpretability .concreteRoundtrip x y f =
        realizeHere .after x (δ ⟦ y ⟧) (obs .takeHome x y f) ∙
        cong (λ k → k ⋆⟨ C ⟩ concreteTransition (δ ⟦ y ⟧)) (recoverConcrete I read write x y f)

  -- Existing callers with unique lifts get the same guarantees.
  alignedRealization = λ (ff : FaithfulInterpretability (converseSpan I)) →
    realizationFromInterpretability (faithful→ordinary (converseSpan I) ff)
  alignedObservation = λ (fj : FaithfulInterpretability I) →
    observationFromInterpretability I (faithful→ordinary I fj)
  alignedInterpretation = λ (fj : FaithfulInterpretability I) →
    interpretationWithAdvance (faithful→ordinary I fj)
  alignedAdjunction = λ (fj : FaithfulInterpretability I) (T : Functor B B)
                        (δ : NatTrans (𝟙⟨ B ⟩) T)
                        (ff : FaithfulInterpretability (converseSpan I)) →
    adjunctionFromInterpretability (faithful→ordinary I fj) T δ
      (faithful→ordinary (converseSpan I) ff)
