{-
  Does stitching change which answers we accept? A mixed transition
  of the stack carries exactly the evidence of compositeCorrespondence.
  The latter names the middle transition m separately. Recover it
  from the layer that supplied it, keeping both witness transitions.

  For example, bytecode writes a receipt. Two witnesses can group the
  same machine writes differently. The comparison keeps that distinction
  in both directions. Only the extra copy of the bytecode transition
  and the proof that it agrees with the original are redundant.

  Both comparisons are isomorphisms, even when some transitions have
  no interpretation or have several. No choices of lifts are required.
-}
module Towers.Skew.Coherence.Correspondence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test using (Test)
import Towers.Skew.Pair as Pair
open import Towers.Skew.Trips
open import Towers.Skew.Base
open import Towers.Skew.Coherence.Composition

alignedAnswers : ∀ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) r o h f →
  Iso (alignedCorrespondence I r o h f)
      (SkewImplementation.correspondence (aligned I) r o h f)
alignedAnswers I r o h f = idIso

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : SkewImplementation A M) (L : SkewImplementation M C)
         (toObservation toRealization : Test M) where
  private
    module U = SkewImplementation U
    module L = SkewImplementation L
    module S = Stack U L toObservation toRealization
    module Both = SkewImplementation S.stack
    module M = Category M
  open Iso

  -- R → O. The lower witness l reports m. The upper witness w
  -- accounts for the realization slack d, then m, then observation
  -- slack u. Read the comparison from the existing API to the stack.
  observationAnswers : ∀ r o h f →
    Iso (compositeCorrespondence U.crossings L.crossings toObservation toRealization
          U.correspondence L.correspondence r o h f)
        (Both.correspondence r o h f)
  observationAnswers ((_ , d) , _) ((_ , u) , _) h f .fun
    (m , (l , pf , pm) , (w , eq , ph)) =
      ((w , l) , cong (λ n → (d M.⋆ n) M.⋆ u) pm ∙ sym eq) , pf , ph
  observationAnswers r o h f .inv (((w , l) , eq) , pf , ph) =
    L.abstractTransition l , (l , pf , refl) , (w , sym eq , ph)
  observationAnswers r o h f .sec (((w , l) , eq) , pf , ph) i =
    ((w , l) , M.isSetHom _ _ (refl ∙ eq) eq i) , pf , ph
  observationAnswers ((_ , d) , _) ((_ , u) , _) h f .ret
    (m , (l , pf , pm) , (w , eq , ph)) i =
      pm i , (l , pf , λ j → pm (i ∧ j)) ,
      (w , isProp→PathP (λ j → M.isSetHom (U.concreteTransition w)
        ((d M.⋆ pm j) M.⋆ u))
        (sym (cong (λ n → (d M.⋆ n) M.⋆ u) pm ∙ sym eq)) eq i , ph)

  -- O → R. Now the upper witness supplies m and the lower one
  -- accounts for both stretches of slack around it.
  realizationAnswers : ∀ o r f h →
    Iso (compositeCorrespondence (Pair.reverseSkew L.crossings) (Pair.reverseSkew U.crossings)
          toRealization toObservation L.reverseCorrespondence U.reverseCorrespondence o r f h)
        (Both.reverseCorrespondence o r f h)
  realizationAnswers ((_ , u) , _) ((_ , d) , _) f h .fun
    (m , (w , ph , pm) , (l , eq , pf)) =
      ((w , l) , cong (λ n → (u M.⋆ n) M.⋆ d) pm ∙ sym eq) , ph , pf
  realizationAnswers o r f h .inv (((w , l) , eq) , ph , pf) =
    U.concreteTransition w , (w , ph , refl) , (l , sym eq , pf)
  realizationAnswers o r f h .sec (((w , l) , eq) , ph , pf) i =
    ((w , l) , M.isSetHom _ _ (refl ∙ eq) eq i) , ph , pf
  realizationAnswers ((_ , u) , _) ((_ , d) , _) f h .ret
    (m , (w , ph , pm) , (l , eq , pf)) i =
      pm i , (w , ph , λ j → pm (i ∧ j)) ,
      (l , isProp→PathP (λ j → M.isSetHom (L.abstractTransition l)
        ((u M.⋆ pm j) M.⋆ d))
        (sym (cong (λ n → (u M.⋆ n) M.⋆ d) pm ∙ sym eq)) eq i , pf)
