{-
  Translate a transition to the other computation and back.
  How much may change? We require the original transition followed
  by a prescribed advance at the destination. The same advance
  must account for both round trips, whichever side we start on.

  Experimental. The computational motivation remains insufficient.
  Open question. How does recovery between fixed crossings relate to
  bisimulation, where matching a transition may also require finding a
  destination witness?

  In Experiments.Adjunction.Examples the machine omits a flag that the debugger
  always reports as set. A round trip may set the flag, but it must
  preserve an independent event. Setting the flag on return cannot
  make up for losing that event.

  Fix an observation o at the start and a realization r at the end.
  Both translations use those same witnesses. This is why up differs
  from an ordinary excursion through the concrete computation, which
  starts at a realization and ends at an observation.

  The advance takes r to T r. We choose it once per r, independently
  of o and the transition. Its abstract and concrete parts must each
  fit their budget. AdjunctionUpToSimple takes both recovery laws as
  hypotheses. Ordinary interpretability alone gives us neither law.

  With identity advance, exactRoundtripIso proves that the translations
  are inverse for each o and r. When observation and realization come
  from functors, Experiments.Adjunction.Functors turns this into an ordinary adjunction.
-}
module Towers.Experiments.Adjunction.RoundtripRecovery where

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

    -- An ordinary excursion through C starts at a realization and
    -- ends at an observation. Here we need the same o and r as on
    -- the way down. Exchange the computations while keeping o first
    -- and r last. Only the abstract destination moves, to that of T r.
    interpreting : Functor R R → SkewImplementation C A
    interpreting T .observe = S.converseSpan (observe I)
    interpreting T .realize = S.span R R.concreteLeg (R.abstractLeg ∘F T)

  -- Reuse the excursion laws so moving either switch still commutes
  -- with translation. Here the work between switches is concrete.
  TransitionInterpretation : Functor R R → Type ℓ
  TransitionInterpretation T = ExcursionThroughAbstract (interpreting T)

  -- T chooses the new realization. advance says how to reach it.
  -- For a change g from r to s, we can take g then advance at s,
  -- or advance at r then take T g. Naturality says these agree.
  -- P tests the abstract part of the advance, S the concrete part.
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
      abstractRoundtripRecovery : ∀ o r →
        Roundtrip A C (down .takeHome o r) (interpretTransition o r)
          (R.abstractTransition (advance ⟦ r ⟧))

      -- Starting in C, interpretation already ends at T r. Realize
      -- there. The concrete part of the same advance must suffice.
      concreteRoundtripRecovery : ∀ o r →
        Roundtrip C A (interpretTransition o r) (down .takeHome o (T ⟅ r ⟆))
          (R.concreteTransition (advance ⟦ r ⟧))

  open AdjunctionUpToSimple

  -- Removing zero slack uses only functoriality and the identity laws.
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
