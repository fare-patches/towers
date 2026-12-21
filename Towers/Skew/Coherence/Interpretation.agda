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
open import Towers.Skew.Coherence
open import Towers.Skew.Base using (reverseSkew)
open import Towers.Skew.Excursion
open import Towers.Skew.Interpretability

module _ {ℓ} {A C : Computation {ℓ}} (I : Coherent A C) where
  open Coherent I
  private
    module A = Category A
    module C = Category C

  open Excursion
  fromInterpretability : Interpretability skew correspondence →
    ExcursionThroughConcrete skew
  fromInterpretability ok .takeHome = interpret skew correspondence ok
  fromInterpretability ok .before {r} {s} g o f =
    PT.rec (A.isSetHom _ _)
      (λ { (h , t , pf , ph) →
        interpretAgrees skew correspondence ok r o _
          ((abstractTransition g A.⋆ h) , (g W.⋆ t) ,
           (Functor.F-seq concreteLeg g t ∙ cong (concreteTransition g C.⋆_) pf) ,
           (Functor.F-seq abstractLeg g t ∙ cong (abstractTransition g A.⋆_) ph))
        ∙ cong (abstractTransition g A.⋆_)
            (sym (interpretAgrees skew correspondence ok s o f (h , t , pf , ph))) })
      (ok .fst s o f)
  fromInterpretability ok .after r {o} {v} g f =
    PT.rec (A.isSetHom _ _)
      (λ { (h , t , pf , ph) →
        interpretAgrees skew correspondence ok r v _
          ((h A.⋆ abstractTransition g) , (t W.⋆ g) ,
           (Functor.F-seq concreteLeg t g ∙ cong (C._⋆ concreteTransition g) pf) ,
           (Functor.F-seq abstractLeg t g ∙ cong (A._⋆ abstractTransition g) ph))
        ∙ cong (A._⋆ abstractTransition g)
            (sym (interpretAgrees skew correspondence ok r o f (h , t , pf , ph))) })
      (ok .fst r o f)

-- The opposite direction uses a separate hypothesis.
fromReverseInterpretability : ∀ {ℓ} {A C : Computation {ℓ}} (I : Coherent A C) →
  Interpretability (reverseSkew (Coherent.skew I)) (Coherent.reverseCorrespondence I) →
  ExcursionThroughAbstract (Coherent.skew I)
fromReverseInterpretability I ok .Excursion.takeHome =
  fromInterpretability (switch I) ok .Excursion.takeHome
fromReverseInterpretability I ok .Excursion.before =
  fromInterpretability (switch I) ok .Excursion.before
fromReverseInterpretability I ok .Excursion.after =
  fromInterpretability (switch I) ok .Excursion.after

open import Cubical.Foundations.Isomorphism using (Iso)
open import Towers.Test using (Test)
open import Towers.Skew.Coherence.Composition
open import Towers.Skew.Coherence.Correspondence
open import Towers.Skew.Interpretability.Composition using (interpretabilityCompose)

-- Reuse the existing composition theorem. Convert only the evidence,
-- leaving the abstract answer itself untouched.
module _ {ℓ} {A M C : Computation {ℓ}} (U : Coherent A M) (L : Coherent M C)
         (toObservation toRealization : Test M) where
  private
    module U = Coherent U
    module L = Coherent L
    module Both = Coherent (Stack.stack U L toObservation toRealization)
    compare = observationAnswers U L toObservation toRealization

  stackInterpretability :
    Interpretability U.skew U.correspondence →
    Interpretability L.skew L.correspondence →
    Interpretability Both.skew Both.correspondence
  stackInterpretability upper lower = exists , agree
    where
    old = interpretabilityCompose U.skew L.skew toObservation toRealization
      U.correspondence L.correspondence upper lower

    exists : WeakInterpretability Both.skew Both.correspondence
    exists r o f = PT.map (λ (h , w) → h , Iso.fun (compare r o h f) w)
      (old .fst r o f)

    agree : Agreement Both.skew Both.correspondence
    agree r o f (h , v) (k , w) = old .snd r o f
      (h , Iso.inv (compare r o h f) v) (k , Iso.inv (compare r o k f) w)

open import Cubical.Foundations.HLevels using (isContrRetract)
open import Towers.Skew.Interpretability.Strong using (StrongInterpretability)
import Towers.Skew.Interpretability.Composition as PairComposition
import Towers.Skew.Interpretability.StrongComposition as PairStrong
import Towers.Skew.Trips as Trips

-- The comparison keeps the witness itself. Consequently the same
-- construction transports both uniqueness guarantees as well.
module _ {ℓ} {A M C : Computation {ℓ}} (U : Coherent A M)
         (L : Coherent M C) (up down : Test M) where
  private
    module U = Coherent U
    module L = Coherent L
    module S = Stack U L up down
    module Both = Coherent S.stack
    old = Trips.compositeCorrespondence U.skew L.skew up down
            U.correspondence L.correspondence

    recover : FaithfulInterpretability S.B.composite old →
      FaithfulInterpretability Both.skew Both.correspondence
    recover unique r o f = isContrRetract
      (λ (h , w) → h , Iso.inv (observationAnswers U L up down r o h f) w)
      (λ (h , w) → h , Iso.fun (observationAnswers U L up down r o h f) w)
      (λ (h , w) i → h , Iso.sec (observationAnswers U L up down r o h f) w i) (unique r o f)

  stackFaithfulInterpretability :
    FaithfulInterpretability U.skew U.correspondence → FaithfulInterpretability L.skew L.correspondence →
    FaithfulInterpretability Both.skew Both.correspondence
  stackFaithfulInterpretability hi lo = recover
    (PairComposition.faithfulInterpretabilityCompose U.skew L.skew
      up down U.correspondence L.correspondence hi lo)

  stackStrongInterpretability : (outerUp outerDown : Test C) →
    StrongInterpretability U.skew U.correspondence up down →
    StrongInterpretability L.skew L.correspondence outerUp outerDown →
    StrongInterpretability Both.skew Both.correspondence outerUp outerDown
  stackStrongInterpretability outerUp outerDown hi lo =
    result .fst , recover (result .snd)
    where
    result = PairStrong.strongInterpretabilityCompose U.skew L.skew
      up down outerUp outerDown U.correspondence L.correspondence hi lo
