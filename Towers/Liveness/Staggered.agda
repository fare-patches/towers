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

  Cubical supplies the displayed-category machinery used below.
  The general Comma construction lives in cubical-categorical-logic
  (Cubical.Categories.Displayed.Instances.Comma), which also supplies
  the two projections. We keep this instance local so Towers can
  depend on Cubical alone.
-}
module Towers.Liveness.Staggered where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.TotalCategory.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Cubical.Categories.Displayed.Instances.Reindex.Base
import Cubical.Categories.Span.Base as S
open import Towers.Implementation

private
  module _ {ℓ} (M : Computation {ℓ}) where
    open StructureOver
    module M = Category M

    -- The comma construction. A morphism is a commuting square.
    squares : StructureOver (M ×C M) ℓ ℓ
    squares .ob[_] (m , n) = M [ m , n ]
    squares .Hom[_][_,_] (u , v) d e = d M.⋆ v ≡ u M.⋆ e
    squares .idᴰ = M.⋆IdR _ ∙ sym (M.⋆IdL _)
    squares ._⋆ᴰ_ {f = u , v} {u' , v'} {d} {e} {r} p q =
      sym (M.⋆Assoc d v v') ∙ cong (M._⋆ v') p ∙
      M.⋆Assoc u e v' ∙ cong (u M.⋆_) q ∙ sym (M.⋆Assoc u u' r)
    squares .isPropHomᴰ = M.isSetHom _ _

module _ {ℓ} {A M C : Computation {ℓ}}
         (U : Implementation A M) (L : Implementation M C) where
  private
    module VU = View U
    module VL = View L
    middle = reindex (StructureOver→Catᴰ (squares M)) (VU.j ×F VL.φ)

  -- The middle match is an effect jᵁ x → φᴸ y, whereas I⋆ uses a path.
  staggered : Implementation A C
  staggered .S.Span.apex = ∫C middle
  staggered .S.Span.left .Functor.F-ob s = VU.φ ⟅ s .fst .fst ⟆
  staggered .S.Span.left .Functor.F-hom f = Functor.F-hom VU.φ (f .fst .fst)
  staggered .S.Span.left .Functor.F-id = Functor.F-id VU.φ
  staggered .S.Span.left .Functor.F-seq f g =
    Functor.F-seq VU.φ (f .fst .fst) (g .fst .fst)
  staggered .S.Span.right .Functor.F-ob s = VL.concrete (s .fst .snd)
  staggered .S.Span.right .Functor.F-hom f = VL.effect (f .fst .snd)
  staggered .S.Span.right .Functor.F-id = Functor.F-id VL.j
  staggered .S.Span.right .Functor.F-seq f g =
    Functor.F-seq VL.j (f .fst .snd) (g .fst .snd)
