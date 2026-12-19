{-
  An observation can lag behind the current state by an effect d.
  After a new concrete effect f, a response g leaves a residual e:

      d ⋆ f ≡ j g ⋆ e

  Only f must meet the input test. The residual e becomes the starting
  lag for the next interval. No inverse or cancellation is assumed.
-}
module Towers.Liveness.Staggered.Base where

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
open import Towers.Test
open import Towers.Runs.Base using (module Runs)

private
  module _ {ℓ} (M : System {ℓ}) where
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

module _ {ℓ} {A M C : System {ℓ}}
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

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  StaggeredBoundedLiveness : Test A → Test C → Type ℓ
  StaggeredBoundedLiveness P Q = (x : O.ob) {c z : Category.ob C}
    (d : C [ concrete x , c ]) (f : C [ c , z ]) → Q f →
    Σ[ y ∈ O.ob ] Σ[ g ∈ O.Hom[ x , y ] ] Σ[ e ∈ C [ concrete y , z ] ]
      ((d ⋆⟨ C ⟩ f) ≡ (effect g ⋆⟨ C ⟩ e)) × P (Functor.F-hom φ g)

  -- A position of the run supplies the end of the residual, so the
  -- observation itself can fall strictly inside a supplied step.
  StaggeredLiveness : Test A → Test C → Type (ℓ-suc ℓ)
  StaggeredLiveness = Runs.StrongLiveness (staggered I (idImpl C))
