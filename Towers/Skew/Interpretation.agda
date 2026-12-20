{-
  How can we interpret a concrete transition that begins at an
  observation but ends where we can resume? For each destination,
  choose a way to reach an observation and a way to advance from
  what it reports to the desired abstract state. We show that this
  recipe respects changes at both ends of the transition.

  A debugger might find a result in a register on resumption but
  only read it after a store. Arrange to finish the store, interpret
  the entire transition up to that checkpoint, then account for any
  remaining abstract work.

  checkpoint chooses the observation. The concrete delay and abstract
  comparison must agree with changes of destination. These are the
  two naturality conditions used below. Recovery of the original
  transition and bounds on the extra work are separate obligations.
-}
module Towers.Skew.Interpretation where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Excursion
open import Towers.Skew.Transposition
open import Towers.Skew.AlignedAdjunction using (alignedRealization)

open SkewImplementation
open Excursion
open NatTrans
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module O = View (observe I)
    module R = View (realize I)
    module A = Category A
    module C = Category C

  -- Only the fully faithful part of observation soundness is needed.
  -- The witnesses at both ends of the extended transition are already known.
  module _ (ff : isFullyFaithful O.φ) (T : Functor R.O R.O)
           (checkpoint : Functor R.O O.O)
           (delay : NatTrans R.j (O.φ ∘F checkpoint))
           (compare : NatTrans (O.j ∘F checkpoint) (R.φ ∘F T)) where
    private
      read = alignedRealization (observe I) ff
      -- Both endpoints are now observations. Full faithfulness of the
      -- leg into C lets read recover the change of observations and
      -- project it into A.
      report : ∀ o r → C [ O.φ ⟅ o ⟆ , O.φ ⟅ checkpoint ⟅ r ⟆ ⟆ ] →
        A [ O.concrete o , O.concrete (checkpoint ⟅ r ⟆) ]
      report o r = read .takeHome o (checkpoint ⟅ r ⟆)

    -- Delay after f in C, report from o to checkpoint r, then follow
    -- compare in A to the meaning of T r. All three steps go forward.
    interpretAfterObservation : TransitionInterpretation I T
    interpretAfterObservation .takeHome o r f =
      report o r (f C.⋆ delay ⟦ r ⟧) A.⋆ compare ⟦ r ⟧
    interpretAfterObservation .before {o} {o'} u r f =
      cong (A._⋆ compare ⟦ r ⟧)
        (cong (report o r) (C.⋆Assoc _ f _) ∙
         read .before u _ (f C.⋆ delay ⟦ r ⟧)) ∙ A.⋆Assoc _ _ _
    -- Changing r by v changes both the chosen checkpoint and T r.
    -- Move v past delay, use the switch law for read, then move the
    -- change of checkpoint past compare.
    interpretAfterObservation .after o {r} {r'} v f =
      let g = f C.⋆ delay ⟦ r ⟧
          h = report o r g
          eq = C.⋆Assoc f (R.effect v) _ ∙
            cong (f C.⋆_) (N-hom delay v) ∙ sym (C.⋆Assoc f _ _)
      in cong (A._⋆ compare ⟦ r' ⟧)
           (cong (report o r') eq ∙ read .after o (F-hom checkpoint v) g) ∙
         A.⋆Assoc h _ _ ∙ cong (h A.⋆_) (N-hom compare v) ∙
         sym (A.⋆Assoc h _ _)
