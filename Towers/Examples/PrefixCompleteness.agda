{-
  The caller requests h from a. The current observation has already
  advanced by e from a. Both the old and new overshoots must be
  admissible. The request must be honored even if e committed to a
  branch, so this is stronger than asking from the current observation.
-}
module Towers.Examples.PrefixCompleteness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
import Cubical.Categories.Span as S
open import Towers.Implementation
open import Towers.Liveness.Staggered
open import Towers.Test

module _ {ℓ} {A C : System {ℓ}} (I : Implementation A C) where
  open View I

  StaggeredPrefixCompleteness : Test A → Type ℓ
  StaggeredPrefixCompleteness admissible =
    (x : O.ob) {a z : Category.ob A}
    (e : A [ a , φ ⟅ x ⟆ ]) → admissible e → (h : A [ a , z ]) →
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ] Σ[ k ∈ A [ z , φ ⟅ y ⟆ ] ]
      admissible k × ((e ⋆⟨ A ⟩ Functor.F-hom φ f) ≡ (h ⋆⟨ A ⟩ k))

module _ {ℓ} {A M C : System {ℓ}} (U : Implementation A M)
         (L : Implementation M C) (middle : Test M) where
  private
    module V = View (staggered U L)
    allowed : V.O.ob → Type ℓ
    allowed s = middle (s .snd)
    inclusion = FullInclusion V.O allowed

  -- Restrict objects only. Pasting squares never composes their lags.
  restrictedStaggered : Implementation A C
  restrictedStaggered = S.span (FullSubcategory V.O allowed)
    (V.φ ∘F inclusion) (V.j ∘F inclusion)

  staggeredPrefixCompose : (abstractLag : Test A) →
    StaggeredPrefixCompleteness U abstractLag →
    StaggeredPrefixCompleteness L middle →
    StaggeredPrefixCompleteness restrictedStaggered abstractLag
  staggeredPrefixCompose _ hi lo (((x , y) , d) , sd) e se h
    with hi x e se h
  ... | u , f , k , sk , upperSquare with lo y d sd (View.effect U f)
  ... | v , g , r , sr , middleSquare =
    (((u , v) , r) , sr) , ((f , g) , middleSquare) , k , sk , upperSquare
