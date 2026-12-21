{-
  Translate a transition to the other computation and back. What
  must survive? We require the original transition followed by a
  prescribed advance. The destination determines that advance,
  independently of how we got there.

  Resuming a program may set a flag. Translating a transition there
  and back may add the flag update, but must still account for every
  event before it. Both translations must agree on which update it is.

  With identity advance we prove that translation gives a bijection
  between transitions with these endpoints. For functors
  this is the hom formulation of an adjunction (Skew.Functors).
-}
module Towers.Skew.RoundtripRecovery where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
import Cubical.Categories.Span.Base as S
open import Towers.Implementation
open import Towers.Test
open import Towers.Skew.Base
open import Towers.Skew.Excursion

open SkewImplementation
open Excursion

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  private
    open DirectionalSkewView I
    module A = Category A
    module C = Category C

    -- Keep the same witnesses. Exchange abstract and concrete transitions.
    interpreting : Functor R R → SkewImplementation C A
    interpreting T .observe = S.converseSpan (observe I)
    interpreting T .realize = S.span R R.concreteLeg (R.abstractLeg ∘F T)

  -- Keep the original observation o and realization r as endpoints.
  -- Read the concrete transition ending at r as an abstract transition
  -- ending at the meaning of T r. This is why interpreting changes
  -- the abstract leg of realization while retaining its concrete leg.
  TransitionInterpretation : Functor R R → Type ℓ
  TransitionInterpretation T = ExcursionThroughAbstract (interpreting T)

  -- advance assigns each r a transition to T r. Naturality says that
  -- advancing before a change of representation agrees with advancing
  -- after it, using T on the change. P and S test the abstract and
  -- concrete projections of that same transition.
  record AdjunctionUpToSimple (P : Test A) (S : Test C)
      (T : Functor R R) (advance : NatTrans (𝟙⟨ R ⟩) T) : Type ℓ where
    no-eta-equality
    field
      down : ExcursionThroughAbstract I
      up : TransitionInterpretation T
      abstractSimple : ∀ r → P (R.abstractTransition (advance ⟦ r ⟧))
      concreteSimple : ∀ r → S (R.concreteTransition (advance ⟦ r ⟧))

    interpretTransition : ∀ o r → C [ O.concreteState o , R.concreteState r ] →
      A [ O.abstractState o , R.abstractState (T ⟅ r ⟆) ]
    interpretTransition = up .takeHome

    field
      -- Realize the source transition h from observation o to
      -- realization r, then interpret the transition up to T r.
      abstractRoundtripRecovery : ∀ o r h →
        interpretTransition o r (down .takeHome o r h)
          ≡ h A.⋆ R.abstractTransition (advance ⟦ r ⟧)
      -- Interpret the concrete transition f first, then realize the result
      -- directly to T r. The same advance accounts for both recoveries.
      concreteRoundtripRecovery : ∀ o r f →
        down .takeHome o (T ⟅ r ⟆) (interpretTransition o r f)
          ≡ f C.⋆ R.concreteTransition (advance ⟦ r ⟧)

  open AdjunctionUpToSimple

  -- Removing a zero lag uses only functoriality and the identity laws.
  -- Fix o and r. With T the identity and no advance, down and up
  -- land at the original endpoints and each undoes the other.
  --
  -- In the notation of Skew.Excursion we get a natural isomorphism
  --   AbstractTransitions[O,R] ≅ ConcreteTransitions[O,R].
  -- Both translations start at observation o and end at realization
  -- r. The before and after laws give naturality in o and r.
  -- The inverse is up, not an excursion through the concrete
  -- computation, which would start at R and end at O.
  exactRoundtripIso : {P : Test A} {S : Test C} →
    AdjunctionUpToSimple P S (𝟙⟨ R ⟩) (idTrans (𝟙⟨ R ⟩)) →
    ∀ o r → Iso (A [ O.abstractState o , R.abstractState r ])
                (C [ O.concreteState o , R.concreteState r ])
  exactRoundtripIso adj o r = iso
    (adj .down .takeHome o r) (interpretTransition adj o r)
    (λ f → adj .concreteRoundtripRecovery o r f ∙
      cong (C._⋆_ f) (Functor.F-id R.concreteLeg) ∙ C.⋆IdR f)
    (λ h → adj .abstractRoundtripRecovery o r h ∙
      cong (A._⋆_ h) (Functor.F-id R.abstractLeg) ∙ A.⋆IdR h)
