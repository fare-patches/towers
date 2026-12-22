{-
  Switch twice and we are back at the same kind of safe point.
  We can move a crossing from the beginning to the end of that
  interval. We keep the transition that justifies the move.

  For example, observe at o, resume at r and observe at o′.
  Either observe at o and account for both intervals abstractly,
  or account for both concretely and observe at o′. The two
  accounts are projections of one change of observation o → o′.

  Baumann2025, §6.1 identifies placements related by such a move.
  We exhibit the move itself. Any report that respects these moves
  agrees on the two placements. This gives the alternating law of
  ElKaoutit2008 (1.1) on witnessed inputs, without requiring a
  translation for every possible input.
-}
module Towers.Skew.Coherence.Roundtrip where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base using (converseSpan)
open import Towers.Implementation
open import Towers.Skew.Base
open import Towers.Skew.Pair using (alignedCorrespondence)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  open SkewImplementation I
  private
    module A = Category A
    module C = Category C

  -- Choose k = observation or realization. The other kind j is
  -- normally the intermediate stop. The same proof works for k = j.
  module AtEnds (k : Kind) where
    private point = atPoint k

    Move : (x z : Point k) →
      A [ abstractState (point x) , abstractState (point z) ] →
      C [ concreteState (point x) , concreteState (point z) ] → Type ℓ
    -- Read the converse span to give the abstract projection first.
    Move x z h f = alignedCorrespondence (converseSpan history) (point x) (point z) f h

    roundtrip : ∀ {j} (x : Point k) (y : Point j) (z : Point k)
      (p : B [ point x , atPoint j y ]) (q : B [ atPoint j y , point z ]) →
      Move x z (abstractTransition p A.⋆ abstractTransition q)
               (concreteTransition p C.⋆ concreteTransition q)
    roundtrip x y z p q =
      (p B.⋆ q) , Functor.F-seq abstractLeg p q , Functor.F-seq concreteLeg p q

    -- Compare any two reports of the interval that agree on a
    -- single witness transition. They may include work outside
    -- the interval, provided that work is fixed in both reports.
    sameReport : ∀ {ℓ′} {Report : Type ℓ′} {x z : Point k}
      (early : A [ abstractState (point x) , abstractState (point z) ] → Report)
      (late : C [ concreteState (point x) , concreteState (point z) ] → Report)
      (slide : ∀ (t : B [ point x , point z ]) → early (abstractTransition t) ≡ late (concreteTransition t))
      {h f} → Move x z h f → early h ≡ late f
    sameReport early late slide (t , a , c) =
      cong early (sym a) ∙ slide t ∙ cong late c
