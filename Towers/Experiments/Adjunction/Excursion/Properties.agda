{-
  If two ways of dividing the work between machine and interpreter
  describe the same source transition, they must also describe the
  same machine transition. We show that this requirement is equivalent
  to checking the two switches separately, one on the way into the
  interpreter and one on the way back to the machine.

  Suppose we execute three iterations of a loop. We can execute the first
  on the machine and interpret the last two, or interpret the first
  two and execute the last on the machine. Why do these transitions agree?
  By before, the first agrees with interpreting all three iterations.
  By after, so does the second.

  Experiments.Adjunction.Excursion proves the general rule (commute) from before and
  after. Here we recover each law by holding the other switch fixed.
  The same argument works with machine and interpreter interchanged.

  For an excursion through the abstract computation, a request
  records an observation, a realization and a source transition
  between their source states. These requests are the objects of
  the comma composite of observe and realize (Baumann2025, §4.2).

  The request also gives us two machine states. What machine
  transition connects them? This time we have to supply an answer.
  That is what takeHome does. When we change where we switch,
  commute says the answers agree after accounting for the work
  we shifted onto or off the machine.

  Thus we have two natural transformations. The one built into the
  comma category has the source transitions as components. The one
  between its outer legs has the machine transitions returned by
  takeHome as components. Its naturality law is precisely commute.
-}
module Towers.Experiments.Adjunction.Excursion.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Towers.Journey
open import Towers.Comma
open import Towers.Experiments.Independent.Pair
open import Towers.Experiments.Adjunction.Excursion

open JourneyPair
open Excursion
open NatTrans

module _ {ℓ} {Home Away : Computation {ℓ}} (I : JourneyPair Home Away) where
  private
    module Away = Category Away
    module Home = Category Home
    open SkewView I
    module Q = Journey (commaCompose (going I) (coming I))

  -- A request ((o , r) , h) fixes the two crossings and the work h
  -- away. The composite starts and ends at Home. Its left and right
  -- legs therefore select the two home states, in that order.
  ExcursionNaturalTransformation : Type ℓ
  ExcursionNaturalTransformation = NatTrans Q.homeLeg Q.awayLeg

  toNaturalTransformation : Excursion I → ExcursionNaturalTransformation
  toNaturalTransformation E .N-ob ((o , r) , h) = E .takeHome o r h
  toNaturalTransformation E .N-hom
    {((o , r) , h)} {((o' , r') , k)} ((f , g) , square) =
    commute E {o} {o'} {r} {r'} f g h k (sym square)

  -- Conversely, read the component at a request as the transition at home.
  -- To recover before, move the going by f and hold r fixed.
  -- To recover after, move the coming by g and hold o fixed.
  fromNaturalTransformation : ExcursionNaturalTransformation → Excursion I
  fromNaturalTransformation α .takeHome o r h = α ⟦ (o , r) , h ⟧
  fromNaturalTransformation α .before {o} {o'} f r h =
    let k = Going.awayTransition f Away.⋆ h
    in sym (Home.⋆IdR _)
       ∙ cong (Home._⋆_ (α ⟦ (o , r) , k ⟧)) (sym (Functor.F-id Coming.homeLeg))
       ∙ sym (α .N-hom {(o , r) , k} {(o' , r) , h}
         ((f , Coming.id) , cong (Away._⋆_ k) (Functor.F-id Coming.awayLeg) ∙ Away.⋆IdR k))
  fromNaturalTransformation α .after o {r} {r'} g h =
    let k = h Away.⋆ Coming.awayTransition g
    in sym (Home.⋆IdL _)
       ∙ cong (λ u → u Home.⋆ α ⟦ (o , r') , k ⟧) (sym (Functor.F-id Going.homeLeg))
       ∙ α .N-hom {(o , r) , h} {(o , r') , k}
         ((Going.id , g) , sym (cong (λ u → u Away.⋆ k)
           (Functor.F-id Going.awayLeg) ∙ Away.⋆IdL k))

  -- Both conversions keep the transition itself. The remaining fields are
  -- equalities of transitions, hence propositions because homs are sets.
  excursionEquiv : Excursion I ≃ ExcursionNaturalTransformation
  excursionEquiv =
    isoToEquiv (iso toNaturalTransformation fromNaturalTransformation sec ret)
    where
    sec : ∀ α → toNaturalTransformation (fromNaturalTransformation α) ≡ α
    sec α i .N-ob = α .N-ob
    sec α i .N-hom f = Home.isSetHom _ _
      (toNaturalTransformation (fromNaturalTransformation α) .N-hom f)
      (α .N-hom f) i

    ret : ∀ E → fromNaturalTransformation (toNaturalTransformation E) ≡ E
    ret E i .takeHome = E .takeHome
    ret E i .before f r h = Home.isSetHom _ _
      (fromNaturalTransformation (toNaturalTransformation E) .before f r h)
      (E .before f r h) i
    ret E i .after o g h = Home.isSetHom _ _
      (fromNaturalTransformation (toNaturalTransformation E) .after o g h)
      (E .after o g h) i

module _ {ℓ} {A C : Computation {ℓ}} (I : JourneyPair A C) where
  excursionThroughConcreteEquiv :
    ExcursionThroughConcrete I ≃ ExcursionNaturalTransformation I
  excursionThroughConcreteEquiv = excursionEquiv I

  excursionThroughAbstractEquiv :
    ExcursionThroughAbstract I ≃ ExcursionNaturalTransformation (reverseSkew I)
  excursionThroughAbstractEquiv = excursionEquiv (reverseSkew I)
