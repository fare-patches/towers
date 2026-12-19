{-
  The debugger knows how to interpret an effect between observations.
  A run ending at a realization may have to continue to a checkpoint.
  Choose that checkpoint once per destination, independently of the run.

  The concrete delay reaches the checkpoint. The abstract comparison
  goes from its reported meaning to the advanced destination. Both
  move forward. Naturality says these choices respect transitions
  between realizations. The round-trip and budget laws remain separate.
-}
module Towers.Skew.Interpretation where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Realization
open import Towers.Skew.Transposition
open import Towers.Skew.AlignedAdjunction using (alignedRealization)

open SkewImplementation
open TransitionRealization
open NatTrans
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module O = View (observe I)
    module R = View (realize I)
    module A = Category A
    module C = Category C

  -- Only the fully faithful part of observation soundness is needed.
  -- The witnesses at both ends of the extended run are already known.
  module _ (ff : isFullyFaithful O.φ) (T : Functor R.O R.O)
           (checkpoint : Functor R.O O.O)
           (delay : NatTrans R.j (O.φ ∘F checkpoint))
           (compare : NatTrans (O.j ∘F checkpoint) (R.φ ∘F T)) where
    private
      read = alignedRealization (observe I) ff
      report : ∀ o r → C [ O.φ ⟅ o ⟆ , O.φ ⟅ checkpoint ⟅ r ⟆ ⟆ ] →
        A [ O.concrete o , O.concrete (checkpoint ⟅ r ⟆) ]
      report o r = read .realizeTransition o (checkpoint ⟅ r ⟆)

    interpretAfterObservation : TransitionInterpretation I T
    interpretAfterObservation .realizeTransition o r f =
      report o r (f C.⋆ delay ⟦ r ⟧) A.⋆ compare ⟦ r ⟧
    interpretAfterObservation .before {o} {o'} u r f =
      cong (A._⋆ compare ⟦ r ⟧)
        (cong (report o r) (C.⋆Assoc _ f _) ∙
         read .before u _ (f C.⋆ delay ⟦ r ⟧)) ∙ A.⋆Assoc _ _ _
    interpretAfterObservation .after o {r} {r'} v f =
      let g = f C.⋆ delay ⟦ r ⟧
          h = report o r g
          eq = C.⋆Assoc f (R.effect v) _ ∙
            cong (f C.⋆_) (N-hom delay v) ∙ sym (C.⋆Assoc f _ _)
      in cong (A._⋆ compare ⟦ r' ⟧)
           (cong (report o r') eq ∙ read .after o (F-hom checkpoint v) g) ∙
         A.⋆Assoc h _ _ ∙ cong (h A.⋆_) (N-hom compare v) ∙
         sym (A.⋆Assoc h _ _)
