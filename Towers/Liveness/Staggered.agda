{-
  Staggered observations form the comma category (jᵁ ↓ φᴸ).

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
module Towers.Liveness.Staggered where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Comma
import Cubical.Categories.Span.Base as S
open import Towers.Implementation

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Implementation A M) (L : Implementation M C) where
  private module P = Comma (View.j U) (View.φ L)

  -- Giving the legs componentwise keeps their functor laws equal by
  -- definition to those of the outer legs, even when stacking layers.
  staggered : Implementation A C
  staggered .S.Span.apex = P.apex
  staggered .S.Span.left .Functor.F-ob s = View.φ U ⟅ P.π₁ ⟅ s ⟆ ⟆
  staggered .S.Span.left .Functor.F-hom f =
    Functor.F-hom (View.φ U) (Functor.F-hom P.π₁ f)
  staggered .S.Span.left .Functor.F-id = Functor.F-id (View.φ U)
  staggered .S.Span.left .Functor.F-seq f g =
    Functor.F-seq (View.φ U) (Functor.F-hom P.π₁ f) (Functor.F-hom P.π₁ g)
  staggered .S.Span.right .Functor.F-ob s = View.concrete L (P.π₂ ⟅ s ⟆)
  staggered .S.Span.right .Functor.F-hom f =
    View.effect L (Functor.F-hom P.π₂ f)
  staggered .S.Span.right .Functor.F-id = Functor.F-id (View.j L)
  staggered .S.Span.right .Functor.F-seq f g =
    Functor.F-seq (View.j L) (Functor.F-hom P.π₂ f) (Functor.F-hom P.π₂ g)
