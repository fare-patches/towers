-- Both layers are prefix complete. Only the lower one overshoots.
module Towers.Overshoot where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Nat.Order
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory
open import Towers.Implementation
import Cubical.Categories.Span as S
open import Towers.Lifting
open import Towers.Skipped using (a; b; c; M; visible; lower; height)


-- 0 → 1 above, 0 → 1 → 2 in the middle, 0 → 2 below.
top = FullSubcategory M visible
high : Implementation top M
high = S.span top 𝟙⟨ top ⟩ (FullInclusion M visible)

upper-prefix : Lifting.IsPrefixComplete high (λ _ → Unit)
upper-prefix x {y} h = y , h , ≤-refl , tt , isProp≤ _ _

lower-prefix : Lifting.IsPrefixComplete lower (λ _ → Unit)
lower-prefix false {a} h =
  false , ≤-refl , ≤-refl , tt , isProp≤ _ _
lower-prefix false {b} h =
  true , zero-≤ , ≤-sucℕ , tt , isProp≤ _ _
lower-prefix false {c} h =
  true , zero-≤ , ≤-refl , tt , isProp≤ _ _
lower-prefix true {a} h = Cubical.Data.Empty.rec (¬-<-zero h)
lower-prefix true {b} h = Cubical.Data.Empty.rec (¬m<m h)
lower-prefix true {c} h = true , ≤-refl , ≤-refl , tt , isProp≤ _ _

fails : Lifting.IsPrefixComplete (high I⋆ lower) (λ _ → Unit) → ⊥
fails pc with pc (((a , tt) , false) , refl) {b , tt} zero-≤
... | (((z , oz) , false) , e) , _ , k , _ =
  ¬-<-zero (subst (λ w → 1 ≤ height w) e k)
... | (((z , oz) , true) , e) , _ = subst visible e oz

-- The same failure for the literal diagram (unrestricted A overshoot).
open import Towers.Diagrams
diagram-high : Diagrams.PrefixComplete high
diagram-high = Diagrams.forget-overshoot high (λ _ → Unit) upper-prefix

diagram-low : Diagrams.PrefixComplete lower
diagram-low = Diagrams.forget-overshoot lower (λ _ → Unit) lower-prefix

diagram-fails : Diagrams.PrefixComplete (high I⋆ lower) → ⊥
diagram-fails pc = fails (λ x {a} h →
  let y , g , k , _ , e = pc x {a} h in
  y , g , k , tt , e)
