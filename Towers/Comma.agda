{-
  Two layers can cooperate even when their crossing points never
  coincide. The first layer supplies a state of the middle computation.
  The second may need a later state. We keep the transition between
  them, called the slack, as part of the composite witness.

  For example, a debugger reads the bytecode state from a machine
  halfway through an assignment. The source debugger can report
  variables only between statements. The bytecode steps that finish
  the assignment supply the slack. On resumption we may need different
  slack to reach a point where the machine can take over.

  Ordinary span composition S.composeSpan U L asks for equality of the middle
  states. Comma composition asks for a transition in the specified
  direction. See Baumann2025, §§2.3 and 4.2, in towers.bib.

  What does “a natural transformation from F π₁ to G π₂” mean here?
  Pick one composite witness w = ((x , y) , d). We can read two
  bytecode states from it. For observation, the first is where the
  machine stopped and the second is where we can read the variables.

      π₁ picks x. Apply F (Journey.awayLeg U) to get the first middle state.
      π₂ picks y. Apply G (Journey.homeLeg L) to get the second middle state.

  What takes us from the first state to the second? We already
  have it. It is d, the slack stored in w.

  Now let both layers advance. Catching up before the advance or
  catching up afterwards must give the same middle transition.
  That is the agreement we require of every change of witness.

  The slack transitions, one per witness, are the components of the natural
  transformation. The agreement is its naturality law. Both are
  already there in the definition of the comma category.
-}
module Towers.Comma where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Comma
import Cubical.Categories.Span.Base as S
open import Cubical.Categories.Instances.FullSubcategory
open import Towers.Journey
open import Towers.Test using (Test)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Journey A M) (L : Journey M C) where
  -- How to read commaCompose U L
  --
  -- Locally φ names homeLeg (left) and j names awayLeg (right).
  -- What matters here is argument order. Write X and Y for the
  -- computations of witnesses of the first and second spans.
  --
  --     U has legs φᵁ : X → A and jᵁ : X → M.
  --     L has legs φᴸ : Y → M and jᴸ : Y → C.
  --
  -- Given x in X and y in Y, which states can we compare? Only
  -- jᵁ x and φᴸ y live in the same computation M. Give those two
  -- functors to Comma, in that order. A state of P.apex is
  --
  --     ((x , y) , d)    with    d : jᵁ x → φᴸ y.
  --
  -- P.π₁ selects x and P.π₂ selects y. The outer legs therefore
  -- relate φᵁ x in A to jᴸ y in C. They forget d, but the witness
  -- retains it. Different ways of reaching the same crossing point can
  -- have different effects.
  --
  -- How does this witness change over time? From ((x , y) , d)
  -- to ((x′ , y′) , e) a transition is ((u , v) , square), where
  -- u : x → x′ in X and v : y → y′ in Y. Read ⋆ left to right.
  --
  --     square : d ⋆ φᴸ v ≡ jᵁ u ⋆ e
  --
  -- We can catch up first (d), then follow the second layer (φᴸ v),
  -- or follow the first layer (jᵁ u), then catch up (e). We require
  -- the same middle transition, including its effects. The outer
  -- legs report φᵁ u and jᴸ v. No slack has to be reversible.
  private module P = Comma (Journey.awayLeg U) (Journey.homeLeg L)

  -- Giving the legs componentwise keeps their functor laws equal by
  -- definition to those of the outer legs, even when stacking layers.
  commaCompose : Journey A C
  commaCompose .S.Span.apex = P.apex
  commaCompose .S.Span.left .Functor.F-ob s = Journey.homeState U (P.π₁ ⟅ s ⟆)
  commaCompose .S.Span.left .Functor.F-hom f =
    Journey.homeTransition U (Functor.F-hom P.π₁ f)
  commaCompose .S.Span.left .Functor.F-id = Functor.F-id (Journey.homeLeg U)
  commaCompose .S.Span.left .Functor.F-seq f g =
    Functor.F-seq (Journey.homeLeg U) (Functor.F-hom P.π₁ f) (Functor.F-hom P.π₁ g)
  commaCompose .S.Span.right .Functor.F-ob s = Journey.awayState L (P.π₂ ⟅ s ⟆)
  commaCompose .S.Span.right .Functor.F-hom f =
    Journey.awayTransition L (Functor.F-hom P.π₂ f)
  commaCompose .S.Span.right .Functor.F-id = Functor.F-id (Journey.awayLeg L)
  commaCompose .S.Span.right .Functor.F-seq f g =
    Functor.F-seq (Journey.awayLeg L) (Functor.F-hom P.π₂ f) (Functor.F-hom P.π₂ g)

{-
  Which argument comes first?

  For an upper skew implementation H and a lower one B, follow the
  direction of travel (Towers.Experiments.Independent.Pair).

    commaCompose (realize H) (realize B)
      Advance from the middle state H produces to one B can realize.

    commaCompose (observe B) (observe H)
      Advance from the middle state B reports to one H can observe.

  Both slack transitions go forward in time. In the debugger example B reports
  the bytecode state and H observes the source state. Realization
  may advance the bytecode further to resume on the machine.

  Why does the identity matter?

  Fix I : Journey A C. Both legs of an identity span are
  identity functors. Substitute them into the type of d above.

    commaCompose (S.idSpan A) I
      ((a , x) , d) with d : a → φᴵ x.
      We start at a and advance to the input of witness x. This is
      the prefix in Towers.Skew.Slack.Span.

    commaCompose (S.idSpan C) (converseSpan I)
      ((c , x) , d) with d : c → jᴵ x.
      Reversing I exchanges its legs. Now c is where we interrupted
      the concrete computation and d takes us to observation x.
      The square for a concrete transition f : c → c′ and a change
      of observation g : x → y becomes

          d ⋆ jᴵ g ≡ f ⋆ e      where e : c′ → jᴵ y.

      Start at x itself, so d is the identity. Then jᴵ g ≡ f ⋆ e.
      This is precisely the equation in Observability. The first
      projection gives f exactly. The extra work e is stored in the
      destination ((c′ , y) , e).

    commaCompose I (S.idSpan C)
      ((x , c) , d) with d : jᴵ x → c.
      We last observed x and have already advanced to c. For a fresh
      transition v : c → c′ the square says d ⋆ v ≡ jᴵ u ⋆ e.
      Thus u accounts for an observable part of the accumulated work
      and e is the slack left for next time. This is how Towers.Liveness
      uses the identity on the right. Only v counts as fresh work.

  The identity contributes a state at one end of d. It is comma
  composition that supplies room for d to be a nonidentity transition.
-}

private
  restrict : ∀ {ℓ} {A C : Computation {ℓ}} (I : Journey A C) →
    (Journey.B.ob I → Type ℓ) → Journey A C
  restrict I P = S.span (FullSubcategory B P) (homeLeg ∘F incl) (awayLeg ∘F incl)
    where
    open Journey I
    incl = FullInclusion B P

-- Every witness z = ((x , y) , d) of commaCompose U L has a slack transition d.
-- restrictedCommaCompose U L S tests that slack (z .snd) against S.
-- A witness now includes evidence sd of S d, giving the pair (z , sd).
-- We keep all commuting squares between admitted witnesses. Composing
-- squares does not concatenate slack transitions, so S need not be closed under
-- composition.
restrictedCommaCompose : ∀ {ℓ} {A M C : Computation {ℓ}} →
  Journey A M → Journey M C → Test M → Journey A C
restrictedCommaCompose U L S = restrict (commaCompose U L) (λ z → S (z .snd))
