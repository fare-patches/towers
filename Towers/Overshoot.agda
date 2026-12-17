-- Both layers are weakly complete. Only the lower one overshoots.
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
open import Towers.Lifting
open import Towers.Skipped using (a; b; c; M; visible; lower)

open Impl {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero}

-- 0 → 1 above, 0 → 1 → 2 in the middle, 0 → 2 below.
top = FullSubcategory M visible
high : Implementation top M
high .Impl.Implementation.isObservable = visible
high .Impl.Implementation.isSimpleA-hom _ = Unit
high .Impl.Implementation.isSimpleC-hom _ = Unit
high .Impl.Implementation.Φ .Functor.F-ob x = x
high .Impl.Implementation.Φ .Functor.F-hom f = f
high .Impl.Implementation.Φ .Functor.F-id = refl
high .Impl.Implementation.Φ .Functor.F-seq _ _ = refl

upper-weak : Lifting.IsWeaklyComplete high
upper-weak x {y} h = y , h , ≤-refl , tt , isProp≤ _ _

lower-weak : Lifting.IsWeaklyComplete lower
lower-weak (false , _) {a} h = (false , tt) , ≤-refl , ≤-refl , tt , isProp≤ _ _
lower-weak (false , _) {b} h = (true , tt) , zero-≤ , ≤-sucℕ , tt , isProp≤ _ _
lower-weak (false , _) {c} h = (true , tt) , zero-≤ , ≤-refl , tt , isProp≤ _ _
lower-weak (true , _) {a} h = Cubical.Data.Empty.rec (¬-<-zero h)
lower-weak (true , _) {b} h = Cubical.Data.Empty.rec (¬m<m h)
lower-weak (true , _) {c} h = (true , tt) , ≤-refl , ≤-refl , tt , isProp≤ _ _

fails : Lifting.IsWeaklyComplete (high I∘ lower) → ⊥
fails weak with weak (false , tt , tt) {b , tt} zero-≤
... | (false , _) , _ , k , _ = ¬-<-zero k
... | (true , _ , ()) , _

-- The same failure for the literal diagram (unrestricted A overshoot).
open import Towers.Diagrams
diagram-high : Diagrams.Weak high
diagram-high = Diagrams.forget-overshoot high upper-weak

diagram-low : Diagrams.Weak lower
diagram-low = Diagrams.forget-overshoot lower lower-weak

diagram-fails : Diagrams.Weak (high I∘ lower) → ⊥
diagram-fails weak with weak (false , tt , tt) {b , tt} zero-≤
... | (false , _) , _ , k , _ = ¬-<-zero k
... | (true , _ , ()) , _
