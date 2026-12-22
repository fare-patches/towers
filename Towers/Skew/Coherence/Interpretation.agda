{-
  Given a realization and an observation, suppose every concrete
  transition in between has an abstract account and all accounts
  agree. Then interpretation automatically respects moving either
  switch along a witness transition.

  For example, realize just before a store or just after it.
  In the first case the interpreter accounts for the store as
  part of the concrete interval. In the second the change of
  realization already accounts for it. Both give the same answer.

  We stitch the supplied change to any witness for the interval.
  Agreement identifies the result. The witness need not be unique,
  and we need no way to realize arbitrary abstract transitions.
-}
module Towers.Skew.Coherence.Interpretation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Skew.Crossings hiding (crossings; correspondence; reverseCorrespondence)
import Towers.Skew.Interpretability as Skew
open import Towers.Skew.Interpretability.ForPair

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open Marked I
  private
    module A = Category A
    module C = Category C

  -- Prepend a change of realization in the bridge. The result is
  -- another explanation, so agreement fixes the abstract transition.
  interpretBefore : (ok : Skew.Interpretability I) → ∀ {r s}
    (g : B [ atPoint realization r , atPoint realization s ]) o
    (f : C [ concreteState (atPoint realization s) , concreteState (atPoint observation o) ]) →
    Skew.interpret I ok r o (concreteTransition g C.⋆ f) ≡
      abstractTransition g A.⋆ Skew.interpret I ok s o f
  interpretBefore ok {r} {s} g o f =
    PT.rec (A.isSetHom _ _)
      (λ { (h , t , pf , ph) →
        Skew.interpretAgrees I ok r o _
          ((abstractTransition g A.⋆ h) , (g B.⋆ t) ,
           (Functor.F-seq concreteLeg g t ∙ cong (concreteTransition g C.⋆_) pf) ,
           (Functor.F-seq abstractLeg g t ∙ cong (abstractTransition g A.⋆_) ph))
        ∙ cong (abstractTransition g A.⋆_)
            (sym (Skew.interpretAgrees I ok s o f (h , t , pf , ph))) })
      (ok .fst s o f)

  -- Append a change of observation. For the other direction apply
  -- these same laws to reverseSkew I with its own interpretability proof.
  interpretAfter : (ok : Skew.Interpretability I) → ∀ r {o v}
    (g : B [ atPoint observation o , atPoint observation v ])
    (f : C [ concreteState (atPoint realization r) , concreteState (atPoint observation o) ]) →
    Skew.interpret I ok r v (f C.⋆ concreteTransition g) ≡
      Skew.interpret I ok r o f A.⋆ abstractTransition g
  interpretAfter ok r {o} {v} g f =
    PT.rec (A.isSetHom _ _)
      (λ { (h , t , pf , ph) →
        Skew.interpretAgrees I ok r v _
          ((h A.⋆ abstractTransition g) , (t B.⋆ g) ,
           (Functor.F-seq concreteLeg t g ∙ cong (C._⋆ concreteTransition g) pf) ,
           (Functor.F-seq abstractLeg t g ∙ cong (A._⋆ abstractTransition g) ph))
        ∙ cong (A._⋆ abstractTransition g)
            (sym (Skew.interpretAgrees I ok r o f (h , t , pf , ph))) })
      (ok .fst r o f)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Towers.Test using (Test)
open import Towers.Skew.Coherence.Composition
open import Towers.Skew.Coherence.Correspondence
open import Towers.Skew.Interpretability.Composition using (interpretabilityCompose)

-- Reuse the existing composition theorem. Convert only the evidence,
-- leaving the abstract answer itself untouched.
module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M) (L : SkewImplementation M C)
         (toObservation toRealization : Test M) where
  private
    module U = Marked U
    module L = Marked L
    module Both = Marked (Stack.stack U L toObservation toRealization)
    compare = observationAnswers U L toObservation toRealization

  stackInterpretability :
    Skew.Interpretability U → Skew.Interpretability L →
    Skew.Interpretability (Stack.stack U L toObservation toRealization)
  stackInterpretability upper lower = exists , agree
    where
    old = interpretabilityCompose U.crossings L.crossings toObservation toRealization
      U.correspondence L.correspondence upper lower

    exists : WeakInterpretability Both.crossings Both.correspondence
    exists r o f = PT.map (λ (h , w) → h , Iso.fun (compare r o h f) w)
      (old .fst r o f)

    agree : Agreement Both.crossings Both.correspondence
    agree r o f (h , v) (k , w) = old .snd r o f
      (h , Iso.inv (compare r o h f) v) (k , Iso.inv (compare r o k f) w)

open import Cubical.Foundations.HLevels using (isContrRetract)
import Towers.Skew.Interpretability.Composition as PairComposition
import Towers.Skew.Interpretability.StrongComposition as PairStrong
import Towers.Skew.Trips as Trips

-- The comparison keeps the witness itself. Consequently the same
-- construction transports both uniqueness guarantees as well.
module _ {ℓ} {A M C : Computation {ℓ}} (U : SkewImplementation A M)
         (L : SkewImplementation M C) (up down : Test M) where
  private
    module U = Marked U
    module L = Marked L
    module S = Stack U L up down
    old = Trips.compositeCorrespondence U.crossings L.crossings up down
            U.correspondence L.correspondence

    recover : FaithfulInterpretability S.B.composite old →
      Skew.FaithfulInterpretability S.stack
    recover unique r o f = isContrRetract
      (λ (h , w) → h , Iso.inv (observationAnswers U L up down r o h f) w)
      (λ (h , w) → h , Iso.fun (observationAnswers U L up down r o h f) w)
      (λ (h , w) i → h , Iso.sec (observationAnswers U L up down r o h f) w i) (unique r o f)

  stackFaithfulInterpretability :
    Skew.FaithfulInterpretability U → Skew.FaithfulInterpretability L →
    Skew.FaithfulInterpretability S.stack
  stackFaithfulInterpretability hi lo = recover
    (PairComposition.faithfulInterpretabilityCompose U.crossings L.crossings
      up down U.correspondence L.correspondence hi lo)

  stackStrongInterpretability : (outerUp outerDown : Test C) →
    Skew.StrongInterpretability U up down →
    Skew.StrongInterpretability L outerUp outerDown →
    Skew.StrongInterpretability S.stack outerUp outerDown
  stackStrongInterpretability outerUp outerDown hi lo =
    result .fst , recover (result .snd)
    where
    result = PairStrong.strongInterpretabilityCompose U.crossings L.crossings
      up down outerUp outerDown U.correspondence L.correspondence hi lo
