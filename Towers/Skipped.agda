-- The lower layer jumps over the only advancing upper safe point.
module Towers.Skipped where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion)
open import Towers.Implementation
open import Towers.Climbing

chain : {X : Type₀} → (X → ℕ) → Category ℓ-zero ℓ-zero
chain {X} rank .Category.ob = X
chain rank .Category.Hom[_,_] a b = rank a ≤ rank b
chain rank .Category.id = ≤-refl
chain rank .Category._⋆_ = ≤-trans
chain rank .Category.⋆IdL _ = isProp≤ _ _
chain rank .Category.⋆IdR _ = isProp≤ _ _
chain rank .Category.⋆Assoc _ _ _ = isProp≤ _ _
chain rank .Category.isSetHom = isProp→isSet isProp≤

data Point : Type₀ where
  a b c : Point

height : Point → ℕ
height a = 0
height b = 1
height c = 2

jump : Bool → Point
jump false = a
jump true = c

rank : Bool → ℕ
rank x = height (jump x)

M = chain height
C = chain rank
open Impl {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero}

lower : Implementation M C
lower .Impl.Implementation.isObservable _ = Unit
lower .Impl.Implementation.isSimpleA-hom _ = Unit
lower .Impl.Implementation.isSimpleC-hom _ = Unit
lower .Impl.Implementation.Φ .Functor.F-ob x = jump (x .fst)
lower .Impl.Implementation.Φ .Functor.F-hom f = f
lower .Impl.Implementation.Φ .Functor.F-id = refl
lower .Impl.Implementation.Φ .Functor.F-seq _ _ = refl

visible : Point → Type₀
visible a = Unit
visible b = Unit
visible c = ⊥

upper : Implementation M M
upper .Impl.Implementation.isObservable = visible
upper .Impl.Implementation.isSimpleA-hom _ = Unit
upper .Impl.Implementation.isSimpleC-hom _ = Unit
upper .Impl.Implementation.Φ = FullInclusion _ _

P Q : Test M
P {x} {y} _ = height x < height y
Q {x} {y} _ = 2 + height x ≤ height y
R : Test C
R {x} {y} _ = 2 + rank x ≤ rank y

open Compose upper lower
lo : Low.BoundedLive Q R
lo x {z} f r = (z , tt) , f , ≤-refl , isProp≤ _ _ , r

hi : High.BoundedLive P Q
hi (a , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (a , _) {b} f q = (b , tt) , f , ≤-refl , isProp≤ _ _ , ≤-refl
hi (a , _) {c} f q = (b , tt) , zero-≤ , ≤-sucℕ , isProp≤ _ _ , ≤-refl
hi (b , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (b , _) {b} f q = Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred q))
hi (b , _) {c} f q = Cubical.Data.Empty.rec (¬m<m q)
hi (c , ()) f q

fails : Both.BoundedLive P R → ⊥
fails live with live (false , tt , tt) {true} zero-≤ ≤-refl
... | (false , _) , _ , _ , _ , p = ¬-<-zero p
... | (true , _ , ()) , _

-- The same jump also defeats ordinary advance preservation. Give the
-- top chain ranks 0,1,1 so no advance is requested from b.
topRank : Point → ℕ
topRank a = 0
topRank b = 1
topRank c = 1

advance : Test M
advance {x} {y} _ = topRank x < topRank y
progress : Test C
progress {x} {y} _ = rank x < rank y

upper-advances : High.AdvancePreserving advance P
upper-advances (a , _) _ _ = (b , tt) , zero-≤ , ≤-refl , ≤-refl
upper-advances (b , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
upper-advances (b , _) {b} _ p = Cubical.Data.Empty.rec (¬m<m p)
upper-advances (b , _) {c} _ p = Cubical.Data.Empty.rec (¬m<m p)
upper-advances (c , ()) _ _

lower-advances : Low.AdvancePreserving P progress
lower-advances (false , _) _ _ = (true , tt) , zero-≤ , ≤-sucℕ , ≤-sucℕ
lower-advances (true , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
lower-advances (true , _) {b} _ p = Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred p))
lower-advances (true , _) {c} _ p = Cubical.Data.Empty.rec (¬m<m p)

advance-fails : Both.AdvancePreserving advance progress → ⊥
advance-fails ap with ap (false , tt , tt) {b} zero-≤ ≤-refl
... | (false , _) , _ , p , _ = ¬m<m p
... | (true , _ , ()) , _
