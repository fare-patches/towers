module Towers.Runs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing
open import Towers.Spans

module _ {ℓ} where

 -- A productive tree of cumulative transitions. Membership may carry a
 -- position in a particular infinite run, even if a transition repeats.
 module Tree (C : Category ℓ ℓ) (x : Category.ob C) where
  Nodes = ∀ {y} → C [ x , y ] → Type ℓ
  Productive : Test C → Nodes → Type ℓ
  Productive S T = ∀ {y} (f : C [ x , y ]) → T f →
    Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ] S g × T (f ⋆⟨ C ⟩ g)
  Closed : Nodes → Type ℓ
  Closed T = ∀ {y z} (f : C [ x , y ]) (g : C [ y , z ]) →
    T (f ⋆⟨ C ⟩ g) → T f

 module Runs {A C : Category ℓ ℓ} (I : Implementation A C) where
  open View I
  Hit : Test A → (x : O.ob) → Tree.Nodes C (concrete x) → Type ℓ
  Hit P x T =
    Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
      T (effect f) × P (Functor.F-hom Φ {x} {y} f)

  -- Ordinary liveness includes cuts within a step. Strong liveness uses
  -- actual positions and use the chosen atomic steps for productivity.
  IsLive : Test A → Test C → Type (ℓ-suc ℓ)
  IsLive P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
    T (Category.id C) → Tree.Productive C _ S T → Tree.Closed C _ T → Hit P x T

  IsStronglyLive : Test A → Test C → Type (ℓ-suc ℓ)
  IsStronglyLive P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
    T (Category.id C) → Tree.Productive C _ S T → Hit P x T

 module Tower {A M C : Category ℓ ℓ} (U : Implementation A M)
              (L : Implementation M C)
              (P : Test A) (Q : Test M) (R : Test C) where
  open Compose U L
  open Composition U L using (stitch)
  module Upper = Runs U
  module Lower = Runs L
  module Composite = Runs (U I⋆ L)

  -- A run rooted at the lower interpretation may start at a state
  -- only path-equal to the upper concrete source.
  module At (x : H.O.ob) where
   Result : ∀ {m} → H.concrete x ≡ m → Tree.Nodes M m → Type ℓ
   Result {m} p T =
     Σ[ u ∈ H.O.ob ] Σ[ h ∈ H.O.Hom[ x , u ] ]
     Σ[ v ∈ M [ m , H.concrete u ] ]
       PathP (λ i → M [ p i , H.concrete u ]) (H.effect h) v ×
       T v × P (Functor.F-hom H.Φ h)

   private
    exact : (T : Tree.Nodes M (H.concrete x)) → Upper.Hit P x T → Result refl T
    exact T (u , h , t , ph) = u , h , H.effect h , refl , t , ph

   live : Upper.IsLive P Q → ∀ {m} (p : H.concrete x ≡ m)
     (T : Tree.Nodes M m) → T (Category.id M) → Tree.Productive M _ Q T →
     Tree.Closed M _ T → Result p T
   live hi = J (λ m p → (T : Tree.Nodes M m) → T (Category.id M) →
     Tree.Productive M _ Q T → Tree.Closed M _ T → Result p T)
     (λ T r n c → exact T (hi x T r n c))

   strong : Upper.IsStronglyLive P Q → ∀ {m} (p : H.concrete x ≡ m)
     (T : Tree.Nodes M m) → T (Category.id M) → Tree.Productive M _ Q T →
     Result p T
   strong hi = J (λ m p → (T : Tree.Nodes M m) → T (Category.id M) →
     Tree.Productive M _ Q T → Result p T)
     (λ T r n → exact T (hi x T r n))

  module Image (x : B.O.ob) (T : Tree.Nodes C (B.concrete x))
               (root : T (Category.id C)) (next : Tree.Productive C _ R T) where
   F = B.Φ
   -- Use equality of endpoint/transition pairs so we can transport the
   -- upper observation evidence without assuming it is unique.
   Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]
   image : (y : B.O.ob) → B.O.Hom[ x , y ] → Arr
   image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

   S : Tree.Nodes M (F ⟅ x ⟆)
   S {m} u = Σ[ y ∈ B.O.ob ] Σ[ f ∈ B.O.Hom[ x , y ] ]
     T (B.effect f) × (image y f ≡ (m , u))

   start : S (Category.id M)
   start = x , Category.id B.O , subst T (sym (Functor.F-id B.j {x})) root ,
      (λ i → _ , Functor.F-id F {x} i)

   Tail : (y : B.O.ob) → B.O.Hom[ x , y ] → Tree.Nodes C (B.concrete y)
   Tail y f g = T (B.effect f ⋆⟨ C ⟩ g)

   here : ∀ y f → T (B.effect f) → Tail y f (Category.id C)
   here y f = subst T (sym (Category.⋆IdR C (B.effect f)))

   more : ∀ y f → Tree.Productive C _ R (Tail y f)
   more y f g t with next (B.effect f ⋆⟨ C ⟩ g) t
   ... | z , h , rh , th = z , h , rh ,
     subst T (Category.⋆Assoc C (B.effect f) g h) th

   step : (∀ y f → T (B.effect f) → Lower.Hit Q y (Tail y f)) →
     Tree.Productive M _ Q S
   step hit u (y , f , tf , eq) with hit y f tf
   ... | z , g , tg , qg = subst Extend eq
     (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
       (z , (f ⋆⟨ B.O ⟩ g) , subst T (sym (Functor.F-seq B.j f g)) tg ,
         (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
     where
     Extend : Arr → Type ℓ
     Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
       Q w × S (v ⋆⟨ M ⟩ w)

   finish : ∀ u (p : H.concrete u ≡ F ⟅ x ⟆) → At.Result u p S →
     Composite.Hit P ((u , x) , p) T
   finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
     ((w , y) , sym (cong fst eq)) ,
     ((h , g) , stitch p (sym (cong fst eq)) e (λ i → eq (~ i) .snd)) ,
     tg , ph

   closed : Low.Cuts → Tree.Closed C _ T → Tree.Closed M _ S
   closed cuts cut {y = m} u v (y , f , tf , eq)
     with subst Split (sym eq) (v , refl)
     where
     Split : Arr → Type ℓ
     Split (n , h) = Σ[ w ∈ M [ m , n ] ] (u ⋆⟨ M ⟩ w) ≡ h
   ... | w , uw with cuts x y f u w uw
   ... | z , g , r , gr , p , pg =
     z , g , cut (B.effect g) r (subst T (sym gr) tf) , (λ i → p i , pg i)

  live-compose : Upper.IsLive P Q → Lower.IsLive Q R → Low.Cuts →
    Composite.IsLive P R
  live-compose hi lo cuts ((u , x) , p) T root next cut =
    finish u p (At.live u hi p S start (step hit) (closed cuts cut))
    where
    open Image x T root next
    hit : ∀ y f → T (B.effect f) → Lower.Hit Q y (Tail y f)
    hit y f tf = lo y (Tail y f) (here y f tf) (more y f)
      (λ g h t → cut (B.effect f ⋆⟨ C ⟩ g) h
        (subst T (sym (Category.⋆Assoc C (B.effect f) g h)) t))

  -- Q here is the upper atomic-step test. The lower witness must
  -- supply such a step, not merely a nonempty sequence of them.
  strongly-live-compose : Upper.IsStronglyLive P Q → Lower.IsStronglyLive Q R →
    Composite.IsStronglyLive P R
  strongly-live-compose hi lo ((u , x) , p) T root next =
    finish u p (At.strong u hi p S start
      (step λ y f tf → lo y (Tail y f) (here y f tf) (more y f)))
    where open Image x T root next
