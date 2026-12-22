{-
  How can we interpret a concrete transition that begins at an
  observation but ends where we can resume? For each destination,
  choose a way to reach an observation and a way to advance from
  what it reports to the desired abstract state. We show that this
  recipe respects changes at both ends of the transition.

  Experimental. The computational motivation remains insufficient.
  Open question. Could the advance to an observation serve as a sequence
  of silent steps in a weak bisimulation? What makes those steps silent?

  A debugger might find a result in a register on resumption but
  only read it after a store. Arrange to finish the store, interpret
  the entire transition up to that safe point, then account for any
  remaining abstract work.

  observationAtSafePoint chooses a witness for each realization.
  The concrete delay and abstract comparison must agree with changes
  of destination. These are the two naturality conditions used below.
  Recovering the original transition and bounding the extra work
  are separate obligations.
-}
module Towers.Experiments.Adjunction.InterpretationViaObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Adjunction.Excursion
open import Towers.Experiments.Adjunction.Base
open import Towers.Experiments.Adjunction.AlignedAdjunction using (alignedRealization)

open JourneyPair
open Excursion
open NatTrans
open Functor

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  private
    open DirectionalSkewView I
    module A = Category A
    module C = Category C

  -- Only the concrete leg of observation needs to be fully faithful.
  -- The witnesses at both ends of the extended transition are already known.
  module _ (ff : isFullyFaithful O.concreteLeg) (T : Functor R R)
           (observationAtSafePoint : Functor R O)
           (delay : NatTrans R.concreteLeg (O.concreteLeg ∘F observationAtSafePoint))
           (compare : NatTrans (O.abstractLeg ∘F observationAtSafePoint) (R.abstractLeg ∘F T)) where
    private
      read = alignedRealization (observe I) ff
      -- Both endpoints are now observations. Full faithfulness of the
      -- leg into C lets read recover the change of observations and
      -- project it into A.
      report : ∀ o r →
        C [ O.concreteState o , O.concreteState (observationAtSafePoint ⟅ r ⟆) ] →
        A [ O.abstractState o , O.abstractState (observationAtSafePoint ⟅ r ⟆) ]
      report o r = read .takeHome o (observationAtSafePoint ⟅ r ⟆)

    -- After f in C, take delay to the safe point and observe there.
    -- Then follow compare in A to the meaning of T r.
    interpretViaObservation : TransitionInterpretation I T
    interpretViaObservation .takeHome o r f =
      report o r (f C.⋆ delay ⟦ r ⟧) A.⋆ compare ⟦ r ⟧
    interpretViaObservation .before {o} {o'} u r f =
      cong (A._⋆ compare ⟦ r ⟧)
        (cong (report o r) (C.⋆Assoc _ f _) ∙
         read .before u _ (f C.⋆ delay ⟦ r ⟧)) ∙ A.⋆Assoc _ _ _
    -- Changing r by v changes both the chosen safe point and T r.
    -- Move v past delay, use the switch law for read, then move the
    -- change of safe point past compare.
    interpretViaObservation .after o {r} {r'} v f =
      let g = f C.⋆ delay ⟦ r ⟧
          h = report o r g
          eq = C.⋆Assoc f (R.concreteTransition v) _ ∙
            cong (f C.⋆_) (N-hom delay v) ∙ sym (C.⋆Assoc f _ _)
      in cong (A._⋆ compare ⟦ r' ⟧)
           (cong (report o r') eq ∙ read .after o (F-hom observationAtSafePoint v) g) ∙
         A.⋆Assoc h _ _ ∙ cong (h A.⋆_) (N-hom compare v) ∙
         sym (A.⋆Assoc h _ _)
