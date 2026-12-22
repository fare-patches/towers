{-
  Can we make two crossings in succession? The first may leave
  us short of the point where the second can start. Keep the
  intervening transition in the middle computation as slack.

  For example, a parser may deliver one token at a time while
  its client accepts complete lines. From the end of a token we
  can scan to the next newline, provided the test allows it.
  Scanning may consume input, so we must account for it exactly once.

  The order of the arguments follows the trip. To realize, take
  the upper layer first. To observe, take the lower layer first.
  In either direction the slack goes forward. If neither middle
  state can reach the other, see Skew.Composition for how to keep
  a common future instead.

  This construction is the comma category of the two middle legs
  (Baumann2025, §§2.3 and 4.2).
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
  -- A crossing ((x , y) , d) uses x in U, then d in M from
  -- U.awayState x to L.homeState y, then y in L.
  --
  -- If the two bridges advance by u and v, the slack changes
  -- from d to e. The comma square says that doing the old slack
  -- first or the new slack last has exactly the same effect in M.
  --
  --   d ⋆ L.homeTransition v ≡ U.awayTransition u ⋆ e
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

private
  restrict : ∀ {ℓ} {A C : Computation {ℓ}} (I : Journey A C) →
    (Journey.B.ob I → Type ℓ) → Journey A C
  restrict I P = S.span (FullSubcategory B P) (homeLeg ∘F incl) (awayLeg ∘F incl)
    where
    open Journey I
    incl = FullInclusion B P

-- Keep every square between crossings whose slack passes S.
-- Successive squares share their boundary slack. They never concatenate
-- two slack transitions, so S need not be closed under composition.
restrictedCommaCompose : ∀ {ℓ} {A M C : Computation {ℓ}} →
  Journey A M → Journey M C → Test M → Journey A C
restrictedCommaCompose U L S = restrict (commaCompose U L) (λ z → S (z .snd))
