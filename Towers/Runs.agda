{-
  A productive tree describes the prefixes of a run. Ordinary liveness
  allows a cut inside a step. Strong liveness requires a hit at one of
  the chosen positions.
-}
module Towers.Runs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Cuts
open import Towers.Paths

module _ {ℓ} where

  -- A productive tree of cumulative transitions. Membership may carry a
  -- position in a particular infinite run, even if a transition repeats.
  module Tree (C : System {ℓ}) (x : Category.ob C) where
    Nodes = ∀ {y} → C [ x , y ] → Type ℓ
    Productive : Test C → Nodes → Type ℓ
    Productive S T = ∀ {y} (f : C [ x , y ]) → T f →
      Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ] S g × T (f ⋆⟨ C ⟩ g)
    Closed : Nodes → Type ℓ
    Closed T = ∀ {y z} (f : C [ x , y ]) (g : C [ y , z ]) →
      T (f ⋆⟨ C ⟩ g) → T f

  module Runs {A C : System {ℓ}} (I : Implementation A C) where
    open View I
    Hit : Test A → (x : O.ob) → Tree.Nodes C (concrete x) → Type ℓ
    Hit P x T =
      Σ[ y ∈ O.ob ] Σ[ f ∈ O.Hom[ x , y ] ]
        T (effect f) × P (Functor.F-hom Φ {x} {y} f)

    Liveness : Test A → Test C → Type (ℓ-suc ℓ)
    Liveness P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T →
        Tree.Closed C _ T → Hit P x T

    StrongLiveness : Test A → Test C → Type (ℓ-suc ℓ)
    StrongLiveness P S = (x : O.ob) (T : Tree.Nodes C (concrete x)) →
      T (Category.id C) → Tree.Productive C _ S T → Hit P x T

    strong→live : (P : Test A) (S : Test C) → StrongLiveness P S → Liveness P S
    strong→live P S b x T i more _ = b x T i more

    step→strong : (atomic P : Test A) (S : Test C) →
      (∀ {x y} (f : A [ x , y ]) → atomic f → P f) →
      StrongLiveness atomic S → StrongLiveness P S
    step→strong atomic P S sub b x T i more with b x T i more
    ... | y , g , tg , ag = y , g , tg , sub _ ag

  module _ (X : System {ℓ}) where
    open Runs (idImpl X)

    stronglyLiveId : (P : Test X) → StrongLiveness P P
    stronglyLiveId P x T i more with more (Category.id X) i
    ... | y , g , pg , tg = y , g , subst T (Category.⋆IdL X g) tg , pg

    liveId : (P : Test X) → Liveness P P
    liveId P = strong→live P P (stronglyLiveId P)

  module Tower {A M C : System {ℓ}} (U : Implementation A M)
               (L : Implementation M C)
               (P : Test A) (Q : Test M) (R : Test C) where
    module VU = View U
    module VL = View L
    module Upper = Runs U
    module Lower = Runs L
    module Composite = Runs (U I⋆ L)

    -- A run rooted at the lower interpretation may start at a state
    -- only path-equal to the upper concrete source.
    module At (x : VU.O.ob) where
      Result : ∀ {m} → VU.concrete x ≡ m → Tree.Nodes M m → Type ℓ
      Result {m} p T =
        Σ[ u ∈ VU.O.ob ] Σ[ h ∈ VU.O.Hom[ x , u ] ]
        Σ[ v ∈ M [ m , VU.concrete u ] ]
          PathP (λ i → M [ p i , VU.concrete u ]) (VU.effect h) v ×
          T v × P (Functor.F-hom VU.Φ h)

      private
        exact : (T : Tree.Nodes M (VU.concrete x)) →
          Upper.Hit P x T → Result refl T
        exact T (u , h , t , ph) = u , h , VU.effect h , refl , t , ph

      live : Upper.Liveness P Q → ∀ {m} (p : VU.concrete x ≡ m)
        (T : Tree.Nodes M m) → T (Category.id M) → Tree.Productive M _ Q T →
        Tree.Closed M _ T → Result p T
      live hi = J (λ m p → (T : Tree.Nodes M m) → T (Category.id M) →
        Tree.Productive M _ Q T → Tree.Closed M _ T → Result p T)
        (λ T r n c → exact T (hi x T r n c))

      strong : Upper.StrongLiveness P Q → ∀ {m} (p : VU.concrete x ≡ m)
        (T : Tree.Nodes M m) → T (Category.id M) → Tree.Productive M _ Q T →
        Result p T
      strong hi = J (λ m p → (T : Tree.Nodes M m) → T (Category.id M) →
        Tree.Productive M _ Q T → Result p T)
        (λ T r n → exact T (hi x T r n))

    module Image (x : VL.O.ob) (T : Tree.Nodes C (VL.concrete x))
                 (root : T (Category.id C))
                 (next : Tree.Productive C _ R T) where
      F = VL.Φ
      -- Use equality of endpoint/transition pairs so we can transport the
      -- upper observation evidence without assuming it is unique.
      Arr = Σ[ m ∈ Category.ob M ] M [ F ⟅ x ⟆ , m ]
      image : (y : VL.O.ob) → VL.O.Hom[ x , y ] → Arr
      image y f = F ⟅ y ⟆ , Functor.F-hom F {x} {y} f

      S : Tree.Nodes M (F ⟅ x ⟆)
      S {m} u = Σ[ y ∈ VL.O.ob ] Σ[ f ∈ VL.O.Hom[ x , y ] ]
        T (VL.effect f) × (image y f ≡ (m , u))

      start : S (Category.id M)
      start = x , Category.id VL.O ,
        subst T (sym (Functor.F-id VL.j {x})) root ,
         (λ i → _ , Functor.F-id F {x} i)

      Tail : (y : VL.O.ob) → VL.O.Hom[ x , y ] → Tree.Nodes C (VL.concrete y)
      Tail y f g = T (VL.effect f ⋆⟨ C ⟩ g)

      here : ∀ y f → T (VL.effect f) → Tail y f (Category.id C)
      here y f = subst T (sym (Category.⋆IdR C (VL.effect f)))

      more : ∀ y f → Tree.Productive C _ R (Tail y f)
      more y f g t with next (VL.effect f ⋆⟨ C ⟩ g) t
      ... | z , h , rh , th = z , h , rh ,
        subst T (Category.⋆Assoc C (VL.effect f) g h) th

      step : (∀ y f → T (VL.effect f) → Lower.Hit Q y (Tail y f)) →
        Tree.Productive M _ Q S
      step hit u (y , f , tf , eq) with hit y f tf
      ... | z , g , tg , qg = subst Extend eq
        (F ⟅ z ⟆ , Functor.F-hom F {y} {z} g , qg ,
          (z , (f ⋆⟨ VL.O ⟩ g) , subst T (sym (Functor.F-seq VL.j f g)) tg ,
            (λ i → _ , Functor.F-seq F {x} {y} {z} f g i)))
        where
        Extend : Arr → Type ℓ
        Extend (m , v) = Σ[ n ∈ Category.ob M ] Σ[ w ∈ M [ m , n ] ]
          Q w × S (v ⋆⟨ M ⟩ w)

      finish : ∀ u (p : VU.concrete u ≡ F ⟅ x ⟆) → At.Result u p S →
        Composite.Hit P ((u , x) , p) T
      finish u p (w , h , v , e , (y , g , tg , eq) , ph) =
        ((w , y) , sym (cong fst eq)) ,
        ((h , g) , stitch M p (sym (cong fst eq)) e (λ i → eq (~ i) .snd)) ,
        tg , ph

      closed : AdmitsCuts L → Tree.Closed C _ T → Tree.Closed M _ S
      closed cuts cut {y = m} u v (y , f , tf , eq)
        with subst Split (sym eq) (v , refl)
        where
        Split : Arr → Type ℓ
        Split (n , h) = Σ[ w ∈ M [ m , n ] ] (u ⋆⟨ M ⟩ w) ≡ h
      ... | w , uw with cuts x y f u w uw
      ... | z , g , r , gr , p , pg =
        z , g , cut (VL.effect g) r (subst T (sym gr) tf) , (λ i → p i , pg i)

    liveCompose : Upper.Liveness P Q → Lower.Liveness Q R → AdmitsCuts L →
      Composite.Liveness P R
    liveCompose hi lo cuts ((u , x) , p) T root next cut =
      finish u p (At.live u hi p S start (step hit) (closed cuts cut))
      where
      open Image x T root next
      hit : ∀ y f → T (VL.effect f) → Lower.Hit Q y (Tail y f)
      hit y f tf = lo y (Tail y f) (here y f tf) (more y f)
        (λ g h t → cut (VL.effect f ⋆⟨ C ⟩ g) h
          (subst T (sym (Category.⋆Assoc C (VL.effect f) g h)) t))

    -- Q here is the upper atomic-step test. The lower witness must
    -- supply such a step, not merely a nonempty sequence of them.
    stronglyLiveCompose : Upper.StrongLiveness P Q → Lower.StrongLiveness Q R →
      Composite.StrongLiveness P R
    stronglyLiveCompose hi lo ((u , x) , p) T root next =
      finish u p (At.strong u hi p S start
        (step λ y f tf → lo y (Tail y f) (here y f tf) (more y f)))
      where open Image x T root next
