{-
  Between represented endpoints a fully faithful leg lets us recover
  the apex transition. With both legs fully faithful the translations
  are inverse, and interpretation may also append a natural advance.
  Nothing here requires an abstract successor to have a representative.
-}
module Towers.Skew.AlignedAdjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Transposition

open Functor
open ExcursionThroughAbstract
open AdjunctionUpToSimple

private
  module HomLift {ℓ} {O X : Computation {ℓ}} (F : Functor O X)
              (ff : isFullyFaithful F) where
    hom : ∀ x y → O [ x , y ] ≃ X [ F ⟅ x ⟆ , F ⟅ y ⟆ ]
    hom x y = F-hom F , ff x y

    pre : ∀ {x y} (f : O [ x , y ]) z h →
      invEq (hom x z) (F-hom F f ⋆⟨ X ⟩ h) ≡ f ⋆⟨ O ⟩ invEq (hom y z) h
    pre f z h = sym (cong (invEq (hom _ z))
      (F-seq F f _ ∙ cong (Category._⋆_ X (F-hom F f)) (secEq (hom _ z) h)))
      ∙ retEq (hom _ z) _

    post : ∀ x {y z} (g : O [ y , z ]) h →
      invEq (hom x z) (h ⋆⟨ X ⟩ F-hom F g) ≡ invEq (hom x y) h ⋆⟨ O ⟩ g
    post x g h = sym (cong (invEq (hom x _))
      (F-seq F _ g ∙ cong (λ k → k ⋆⟨ X ⟩ F-hom F g) (secEq (hom x _) h)))
      ∙ retEq (hom x _) _

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open View I

  module _ (ff : isFullyFaithful φ) where
    private module L = HomLift φ ff

    alignedRealization : ExcursionThroughAbstract (aligned I)
    alignedRealization .realizeTransition x y h =
      effect (invEq (L.hom x y) h)
    alignedRealization .before f z h =
      cong effect (L.pre f z h) ∙ F-seq j f _
    alignedRealization .after x g h =
      cong effect (L.post x g h) ∙ F-seq j _ g

  module _ (fj : isFullyFaithful j)
           (T : Functor O O) (δ : NatTrans (𝟙⟨ O ⟩) T) where
    private module J = HomLift j fj

    -- Soundness supplies this half even when φ loses information.
    alignedInterpretation : TransitionInterpretation (aligned I) T
    alignedInterpretation .realizeTransition x y f =
      F-hom φ (invEq (J.hom x y) f O.⋆ δ ⟦ y ⟧)
    alignedInterpretation .before u z f =
      cong (F-hom φ) (cong (λ v → v O.⋆ δ ⟦ z ⟧) (J.pre u z f)
        ∙ O.⋆Assoc u _ _) ∙ F-seq φ u _
    alignedInterpretation .after x {y} {z} v f =
      let u = invEq (J.hom x y) f
      in cong (F-hom φ) (cong (λ w → w O.⋆ δ ⟦ z ⟧) (J.post x v f)
        ∙ O.⋆Assoc u v _ ∙ cong (O._⋆_ u) (NatTrans.N-hom δ v)
        ∙ sym (O.⋆Assoc u _ _)) ∙ F-seq φ _ _

    module _ (ff : isFullyFaithful φ) (P : Test A) (S : Test C)
             (p : ∀ r → P (F-hom φ (δ ⟦ r ⟧)))
             (s : ∀ r → S (effect (δ ⟦ r ⟧))) where
      private module L = HomLift φ ff

      alignedAdjunction : AdjunctionUpToSimple (aligned I) P S T δ
      alignedAdjunction .down = alignedRealization ff
      alignedAdjunction .up = alignedInterpretation
      alignedAdjunction .abstractSimple = p
      alignedAdjunction .concreteSimple = s
      alignedAdjunction .abstractRoundtripRecovery x y h =
        F-seq φ _ _ ∙ cong (λ k → k ⋆⟨ A ⟩ F-hom φ (δ ⟦ y ⟧))
          (cong (F-hom φ) (retEq (J.hom x y) _) ∙ secEq (L.hom x y) h)
      alignedAdjunction .concreteRoundtripRecovery x y f =
        cong effect (retEq (L.hom x (T ⟅ y ⟆)) _) ∙ F-seq j _ _ ∙
        cong (λ k → k ⋆⟨ C ⟩ effect (δ ⟦ y ⟧)) (secEq (J.hom x y) f)

-- In the aligned case both endpoints already lie in the same apex.
-- Full faithfulness of the concrete leg recovers the whole run.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (ff : isFullyFaithful (View.j I)) where
  private read = alignedRealization (converseSpan I) ff

  alignedObservation : ExcursionThroughConcrete (aligned I)
  alignedObservation .realizeTransition = read .realizeTransition
  alignedObservation .before = read .before
  alignedObservation .after = read .after
