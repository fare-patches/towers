{-
  A lower transition skips the only upper-observable point of progress.
  Bounded liveness and progress preservation both fail to compose.
-}
module Towers.Counterexamples.Skipped where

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
open import Cubical.Categories.Instances.FullSubcategory
  using (FullInclusion; FullSubcategory)
open import Towers.Implementation
import Cubical.Categories.Span as S
open import Towers.Bounds using (module Bounds)
open import Towers.Progress using (IsProgressPreservingFor)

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

lower : Implementation M C
lower .S.Span.apex = C
lower .S.Span.right = 𝟙⟨ _ ⟩
lower .S.Span.left .Functor.F-ob x = jump x
lower .S.Span.left .Functor.F-hom f = f
lower .S.Span.left .Functor.F-id = refl
lower .S.Span.left .Functor.F-seq _ _ = refl

visible : Point → Type₀
visible a = Unit
visible b = Unit
visible c = ⊥

upper : Implementation M M
upper = S.span (FullSubcategory M visible)
  (FullInclusion _ _) (FullInclusion _ _)

P Q : Test M
P {x} {y} _ = height x < height y
Q {x} {y} _ = 2 + height x ≤ height y
R : Test C
R {x} {y} _ = 2 + rank x ≤ rank y

module Upper = Bounds upper
module Lower = Bounds lower
module Composite = Bounds (upper I⋆ lower)

lo : Lower.IsBoundedlyLive Q R
lo x {z} f r = z , f , ≤-refl , isProp≤ _ _ , r

hi : Upper.IsBoundedlyLive P Q
hi (a , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (a , _) {b} f q = (b , tt) , f , ≤-refl , isProp≤ _ _ , ≤-refl
hi (a , _) {c} f q = (b , tt) , zero-≤ , ≤-sucℕ , isProp≤ _ _ , ≤-refl
hi (b , _) {a} f q = Cubical.Data.Empty.rec (¬-<-zero q)
hi (b , _) {b} f q = Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred q))
hi (b , _) {c} f q = Cubical.Data.Empty.rec (<-irrefl q)
hi (c , ()) f q

fails : Composite.IsBoundedlyLive P R → ⊥
fails live with live (((a , tt) , false) , refl) {true} zero-≤ ≤-refl
... | (((z , oz) , false) , e) , _ , _ , _ , p =
  ¬-<-zero (subst (λ w → 0 < height w) e p)
... | (((z , oz) , true) , e) , _ = subst visible e oz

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

upper-progresses : IsProgressPreservingFor upper abstractProgress P
upper-progresses (a , _) _ _ = (b , tt) , zero-≤ , ≤-refl , ≤-refl
upper-progresses (b , _) {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
upper-progresses (b , _) {b} _ p = Cubical.Data.Empty.rec (<-irrefl p)
upper-progresses (b , _) {c} _ p = Cubical.Data.Empty.rec (<-irrefl p)
upper-progresses (c , ()) _ _

lower-progresses : IsProgressPreservingFor lower P progress
lower-progresses false _ _ = true , zero-≤ , ≤-sucℕ , ≤-sucℕ
lower-progresses true {a} _ p = Cubical.Data.Empty.rec (¬-<-zero p)
lower-progresses true {b} _ p =
  Cubical.Data.Empty.rec (¬-<-zero (pred-≤-pred p))
lower-progresses true {c} _ p = Cubical.Data.Empty.rec (<-irrefl p)

progress-fails :
  IsProgressPreservingFor (upper I⋆ lower) abstractProgress progress → ⊥
progress-fails ap with ap (((a , tt) , false) , refl) {b} zero-≤ ≤-refl
... | ((_ , false) , _) , _ , p , _ = <-irrefl p
... | (((z , oz) , true) , e) , _ = subst visible e oz
