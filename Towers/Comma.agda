{-
  Layers need not synchronize at through-observable points
  (which may not exist), where a lower observation yields a middle
  state immediately observable by the upper layer.
  The same consideration applies in reverse to realization.

  Instead, we allow a lag between the two layers' safe points,
  represented by the middle morphism of a comma category.
  A test may restrict this lag to simple transitions.
  See Baumann2025, sections 2.3 and 4.2, in towers.bib.

  An object pairs an upper observation x and a lower observation y
  with a middle transition d : jᵁ x → φᴸ y. The lower layer may already
  have passed the point the upper layer observed. Requiring a path
  between those points, as in I⋆, would lose that information.

  A morphism is a commuting square. If the upper observation advances
  by u and the lower one by v, the new lag e satisfies

      d ⋆ φᴸ v ≡ jᵁ u ⋆ e

  Taking L to be the identity gives the single-layer liveness rule.
  Only the fresh work v must meet the input test. The next interval
  starts with e. No inverse or cancellation is assumed.
-}
module Towers.Comma where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Comma
import Cubical.Categories.Span.Base as S
open import Cubical.Categories.Instances.FullSubcategory
open import Towers.Implementation
open import Towers.Test using (Test)

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Implementation A M) (L : Implementation M C) where
  private module P = Comma (View.j U) (View.φ L)

  -- Giving the legs componentwise keeps their functor laws equal by
  -- definition to those of the outer legs, even when stacking layers.
  commaCompose : Implementation A C
  commaCompose .S.Span.apex = P.apex
  commaCompose .S.Span.left .Functor.F-ob s = View.φ U ⟅ P.π₁ ⟅ s ⟆ ⟆
  commaCompose .S.Span.left .Functor.F-hom f =
    Functor.F-hom (View.φ U) (Functor.F-hom P.π₁ f)
  commaCompose .S.Span.left .Functor.F-id = Functor.F-id (View.φ U)
  commaCompose .S.Span.left .Functor.F-seq f g =
    Functor.F-seq (View.φ U) (Functor.F-hom P.π₁ f) (Functor.F-hom P.π₁ g)
  commaCompose .S.Span.right .Functor.F-ob s = View.concrete L (P.π₂ ⟅ s ⟆)
  commaCompose .S.Span.right .Functor.F-hom f =
    View.effect L (Functor.F-hom P.π₂ f)
  commaCompose .S.Span.right .Functor.F-id = Functor.F-id (View.j L)
  commaCompose .S.Span.right .Functor.F-seq f g =
    Functor.F-seq (View.j L) (Functor.F-hom P.π₂ f) (Functor.F-hom P.π₂ g)

private
  restrict : ∀ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) →
    (View.O.ob I → Type ℓ) → Implementation A C
  restrict I P = S.span (FullSubcategory O P) (φ ∘F incl) (j ∘F incl)
    where
    open View I
    incl = FullInclusion O P

-- A lag budget limits how far apart the safe points can be. We test
-- the lag at each observation, leaving the commuting squares between
-- admitted observations unchanged. Simple lags need not compose.
commaComposeWithLag : ∀ {ℓ} {A M C : Computation {ℓ}} →
  Implementation A M → Implementation M C → Test M → Implementation A C
commaComposeWithLag U L S = restrict (commaCompose U L) (λ z → S (z .snd))
