{-
  An excursion through the abstract level assigns a machine run to
  each source transition with specified endpoints. Moving the start
  and finish together must preserve agreement between runs.

  For example, a debugger can execute the first instruction separately
  or include it in a requested block. Both runs must agree. The same
  holds for the last instruction.

  The comma composite of observation followed by realization collects
  these requests. Its outer legs select the initial and final machine
  states. An excursion through the abstract level is equivalently a
  natural transformation between those legs. Reversing the implementation
  gives the corresponding result for excursions through the concrete level.

  In the terminology of Baumann2025, §4.2, one can read this as a
  normalized lax counit by factoring each run through its starting
  state. The equivalence below assumes no adjunction.
-}
module Towers.Skew.Excursion.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Implementation
open import Towers.Comma
open import Towers.Skew.Base
open import Towers.Skew.Excursion

open SkewImplementation
open ExcursionThroughAbstract
open NatTrans

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    module A = Category A
    module C = Category C
    open SkewView I
    module Q = View (commaCompose (observe I) (realize I))

  -- A request ((o , r) , h) consists of the starting observation o,
  -- the chosen destination realization r and the source transition h.
  -- Q.φ selects the machine state at o and Q.j the one at r.
  ExcursionNaturalTransformation : Type ℓ
  ExcursionNaturalTransformation = NatTrans Q.φ Q.j

  toNaturalTransformation : ExcursionThroughAbstract I → ExcursionNaturalTransformation
  toNaturalTransformation E .N-ob ((o , r) , h) = E .realizeTransition o r h
  toNaturalTransformation E .N-hom
    {((o , r) , h)} {((o' , r') , k)} ((f , g) , square) =
    translateSquare E {o} {o'} {r} {r'} f g h k (sym square)

  -- Conversely, read the component at a request as the machine run.
  -- To recover before, move the observation by f and hold r fixed.
  -- To recover after, move the realization by g and hold o fixed.
  fromNaturalTransformation : ExcursionNaturalTransformation → ExcursionThroughAbstract I
  fromNaturalTransformation α .realizeTransition o r h = α ⟦ (o , r) , h ⟧
  fromNaturalTransformation α .before {o} {o'} f r h =
    let k = O.abstractTransition f A.⋆ h
    in sym (C.⋆IdR _)
       ∙ cong (C._⋆_ (α ⟦ (o , r) , k ⟧)) (sym (Functor.F-id R.j))
       ∙ sym (α .N-hom {(o , r) , k} {(o' , r) , h}
         ((f , R.id) , cong (A._⋆_ k) (Functor.F-id R.φ) ∙ A.⋆IdR k))
  fromNaturalTransformation α .after o {r} {r'} g h =
    let k = h A.⋆ R.abstractTransition g
    in sym (C.⋆IdL _)
       ∙ cong (λ u → u C.⋆ α ⟦ (o , r') , k ⟧) (sym (Functor.F-id O.j))
       ∙ α .N-hom {(o , r) , h} {(o , r') , k}
         ((O.id , g) , sym (cong (λ u → u A.⋆ k)
           (Functor.F-id O.φ) ∙ A.⋆IdL k))

  -- Both conversions keep the run itself. The remaining fields are
  -- equalities of transitions, hence propositions because homs are sets.
  excursionThroughAbstractEquiv : ExcursionThroughAbstract I ≃ ExcursionNaturalTransformation
  excursionThroughAbstractEquiv =
    isoToEquiv (iso toNaturalTransformation fromNaturalTransformation sec ret)
    where
    sec : ∀ α → toNaturalTransformation (fromNaturalTransformation α) ≡ α
    sec α i .N-ob = α .N-ob
    sec α i .N-hom f = C.isSetHom _ _
      (toNaturalTransformation (fromNaturalTransformation α) .N-hom f)
      (α .N-hom f) i

    ret : ∀ E → fromNaturalTransformation (toNaturalTransformation E) ≡ E
    ret E i .realizeTransition = E .realizeTransition
    ret E i .before f r h = C.isSetHom _ _
      (fromNaturalTransformation (toNaturalTransformation E) .before f r h)
      (E .before f r h) i
    ret E i .after o g h = C.isSetHom _ _
      (fromNaturalTransformation (toNaturalTransformation E) .after o g h)
      (E .after o g h) i

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Now the input is a machine run from a realization to an observation.
  -- The two outer legs select its initial and final source states.
  excursionThroughConcreteEquiv :
    ExcursionThroughConcrete I ≃ ExcursionNaturalTransformation (reverseSkew I)
  excursionThroughConcreteEquiv = excursionThroughAbstractEquiv (reverseSkew I)
