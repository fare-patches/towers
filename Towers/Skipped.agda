-- The lower layer jumps over the only progress upper safe point.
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
open Impl {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero}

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
lo : Low.IsBoundedlyLive Q R
lo x {z} f r = (z , tt) , f , ≤-refl , isProp≤ _ _ , r

hi : High.IsBoundedlyLive P Q
hi (a , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (a , _) {b} f q = (b , tt) , f , ≤-refl , isProp≤ _ _ , ≤-refl
hi (a , _) {c} f q = (b , tt) , zero-≤ , ≤-sucℕ , isProp≤ _ _ , ≤-refl
hi (b , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (b , _) {b} f q = Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred q))
hi (b , _) {c} f q = Cubical.Data.Empty.rec (¬m<m q)
hi (c , ()) f q

fails : Both.IsBoundedlyLive P R → ⊥
fails live with live (false , tt , tt) {true} zero-≤ ≤-refl
... | (false , _) , _ , _ , _ , p = ¬-<-zero p
... | (true , _ , ()) , _

-- The same jump also defeats ordinary progress preservation. Give the
-- top chain ranks 0,1,1 so no progress is requested from b.
topRank : Point → ℕ
topRank a = 0
topRank b = 1
topRank c = 1

abstractProgress : Test M
abstractProgress {x} {y} _ = topRank x < topRank y
progress : Test C
progress {x} {y} _ = rank x < rank y

upper-progresses : High.ProgressPreserving abstractProgress P
upper-progresses (a , _) _ _ = (b , tt) , zero-≤ , ≤-refl , ≤-refl
upper-progresses (b , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
upper-progresses (b , _) {b} _ p = Cubical.Data.Empty.rec (¬m<m p)
upper-progresses (b , _) {c} _ p = Cubical.Data.Empty.rec (¬m<m p)
upper-progresses (c , ()) _ _

lower-progresses : Low.ProgressPreserving P progress
lower-progresses (false , _) _ _ = (true , tt) , zero-≤ , ≤-sucℕ , ≤-sucℕ
lower-progresses (true , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
lower-progresses (true , _) {b} _ p =
  Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred p))
lower-progresses (true , _) {c} _ p = Cubical.Data.Empty.rec (¬m<m p)

progress-fails : Both.ProgressPreserving abstractProgress progress → ⊥
progress-fails ap with ap (false , tt , tt) {b} zero-≤ ≤-refl
... | (false , _) , _ , p , _ = ¬m<m p
... | (true , _ , ()) , _
