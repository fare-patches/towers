{-
  Fix two states already represented in both computations. If each
  transition between them at either level comes from exactly one
  change of witnesses, we can translate it across and back. We can
  also account for a prescribed advance at the destination.

  For example, consider two lossless encodings of an event log.
  Between represented snapshots we can decode a sequence of events
  and encode it again. This says nothing about whether an arbitrary
  new snapshot has an encoding.

  Full faithfulness of a leg is exactly what lets us recover the
  witness transition from its projection. We use the abstract leg
  for realization and the concrete leg for interpretation. With both,
  the two round trips retain just the prescribed extra work.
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
open import Towers.Skew.RoundtripRecovery

open Functor
open Excursion
open AdjunctionUpToSimple

private
  module HomLift {ℓ} {W X : Computation {ℓ}} (F : Functor W X)
              (ff : isFullyFaithful F) where
    -- invEq (hom x y) recovers a transition between witnesses x and y.
    -- pre and post let us recover it before or after extending it at
    -- either endpoint. These are the two switch laws for an excursion.
    hom : ∀ x y → W [ x , y ] ≃ X [ F ⟅ x ⟆ , F ⟅ y ⟆ ]
    hom x y = F-hom F , ff x y

    pre : ∀ {x y} (f : W [ x , y ]) z h →
      invEq (hom x z) (F-hom F f ⋆⟨ X ⟩ h) ≡ f ⋆⟨ W ⟩ invEq (hom y z) h
    pre f z h = sym (cong (invEq (hom _ z))
      (F-seq F f _ ∙ cong (Category._⋆_ X (F-hom F f)) (secEq (hom _ z) h)))
      ∙ retEq (hom _ z) _

    post : ∀ x {y z} (g : W [ y , z ]) h →
      invEq (hom x z) (h ⋆⟨ X ⟩ F-hom F g) ≡ invEq (hom x y) h ⋆⟨ W ⟩ g
    post x g h = sym (cong (invEq (hom x _))
      (F-seq F _ g ∙ cong (λ k → k ⋆⟨ X ⟩ F-hom F g) (secEq (hom x _) h)))
      ∙ retEq (hom x _) _

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  open DirectionalView I

  module _ (ff : isFullyFaithful abstractLeg) where
    private module L = HomLift abstractLeg ff

    alignedRealization : ExcursionThroughAbstract (aligned I)
    alignedRealization .takeHome x y h =
      concreteTransition (invEq (L.hom x y) h)
    alignedRealization .before f z h =
      cong concreteTransition (L.pre f z h) ∙ F-seq concreteLeg f _
    alignedRealization .after x g h =
      cong concreteTransition (L.post x g h) ∙ F-seq concreteLeg _ g

  module _ (fj : isFullyFaithful concreteLeg)
           (T : Functor W W) (δ : NatTrans (𝟙⟨ W ⟩) T) where
    private module J = HomLift concreteLeg fj

    -- Full faithfulness supplies this half even when φ loses information.
    alignedInterpretation : TransitionInterpretation (aligned I) T
    alignedInterpretation .takeHome x y f =
      abstractTransition (invEq (J.hom x y) f W.⋆ δ ⟦ y ⟧)
    alignedInterpretation .before u z f =
      cong (abstractTransition) (cong (λ v → v W.⋆ δ ⟦ z ⟧) (J.pre u z f)
        ∙ W.⋆Assoc u _ _) ∙ F-seq abstractLeg u _
    -- The advance δ at y must commute with the change v from y to z.
    -- That is the use of naturality below.
    alignedInterpretation .after x {y} {z} v f =
      let u = invEq (J.hom x y) f
      in cong (abstractTransition) (cong (λ w → w W.⋆ δ ⟦ z ⟧) (J.post x v f)
        ∙ W.⋆Assoc u v _ ∙ cong (W._⋆_ u) (NatTrans.N-hom δ v)
        ∙ sym (W.⋆Assoc u _ _)) ∙ F-seq abstractLeg _ _

    module _ (ff : isFullyFaithful abstractLeg) (P : Test A) (S : Test C)
             (p : ∀ r → P (abstractTransition (δ ⟦ r ⟧)))
             (s : ∀ r → S (concreteTransition (δ ⟦ r ⟧))) where
      private module L = HomLift abstractLeg ff

      -- p and s check the same advance δ against the two budgets.
      -- In either round trip, recovering the witness transition cancels
      -- the preceding projection, leaving that advance at the end.
      alignedAdjunction : AdjunctionUpToSimple (aligned I) P S T δ
      alignedAdjunction .down = alignedRealization ff
      alignedAdjunction .up = alignedInterpretation
      alignedAdjunction .abstractSimple = p
      alignedAdjunction .concreteSimple = s
      alignedAdjunction .abstractRoundtripRecovery x y h =
        F-seq abstractLeg _ _ ∙ cong (λ k → k ⋆⟨ A ⟩ abstractTransition (δ ⟦ y ⟧))
          (cong (abstractTransition) (retEq (J.hom x y) _) ∙ secEq (L.hom x y) h)
      alignedAdjunction .concreteRoundtripRecovery x y f =
        cong concreteTransition (retEq (L.hom x (T ⟅ y ⟆)) _) ∙ F-seq concreteLeg _ _ ∙
        cong (λ k → k ⋆⟨ C ⟩ concreteTransition (δ ⟦ y ⟧)) (secEq (J.hom x y) f)

-- In the aligned case both endpoints already lie in the same apex.
-- Full faithfulness of the concrete leg recovers the whole transition.
module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (ff : isFullyFaithful (DirectionalView.concreteLeg I)) where
  -- Reverse the span once and reuse all three fields. Agda distinguishes
  -- aligned (converseSpan I) from reverseSkew (aligned I), even though
  -- their two spans agree. Projecting the fields exposes that agreement.
  private read = alignedRealization (converseSpan I) ff

  alignedObservation : ExcursionThroughConcrete (aligned I)
  alignedObservation .takeHome = read .takeHome
  alignedObservation .before = read .before
  alignedObservation .after = read .after
