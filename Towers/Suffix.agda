-- Simple suffixes in the two legs of A ← O → C.
module Towers.Suffix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullSubcategory using (FullInclusion)
open import Cubical.WildCat.Base using (WildCat)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁; rec2)
open import Towers.Implementation
open import Towers.Lifting
open import Towers.Laws
open import Towers.Diagrams
open import Towers.Identity

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 -- At the level of arbitrary spans, exchanging legs is an involution.
 -- It reverses the correspondence, never the direction of an effect.
 -- Taking opposite categories instead would turn suffixes into prefixes.
 module Legs {E X Y : Category ℓ ℓ} (F : Functor E X) (G : Functor E Y)
             (P : Test X) (Q : Test Y) where
  -- A requested X-effect can be extended to the image of an E-effect.
  Extend = (x : Category.ob E) {z : Category.ob X} (h : X [ F ⟅ x ⟆ , z ]) →
    Σ[ y ∈ Category.ob E ] Σ[ g ∈ E [ x , y ] ] Σ[ k ∈ X [ z , F ⟅ y ⟆ ] ]
      P k × (Functor.F-hom F {x} {y} g ≡ (h ⋆⟨ X ⟩ k))

  -- Lift a simple effect exactly, keeping the opposite projection simple.
  Transfer = (x : Category.ob E) {z : Category.ob X} (h : X [ F ⟅ x ⟆ , z ]) → P h →
    Σ[ y ∈ Category.ob E ] Σ[ g ∈ E [ x , y ] ] Q (Functor.F-hom G {x} {y} g) ×
      (Σ[ p ∈ F ⟅ y ⟆ ≡ z ] PathP (λ i → X [ F ⟅ x ⟆ , p i ]) (Functor.F-hom F {x} {y} g) h)

 -- The symmetry below need not act on implementations themselves.
 -- Only j is required to be a full inclusion. Φ can even identify states.
 module Comparison {A C : Category ℓ ℓ} (I : Implementation A C)
                   (P : Test A) (Q : Test C) where
  open Implementation _ _ I
  j = FullInclusion C isObservable
  module Abstract = Legs Φ j P Q
  module Concrete = Legs j Φ Q P
  PrefixComplete = Lifting.IsPrefixComplete I P
  Forward = Diagrams.Forward I P Q

  -- Prefix completeness already has the exact shape of Extend on Φ.
  prefix-law : PrefixComplete ≡ Abstract.Extend
  prefix-law = refl

  observable→extend : IsObservable Q → Concrete.Extend
  observable→extend obs x f with IsObservable.proof obs f (x .snd)
  ... | y , k , oy , sk = (y , oy) , (f ⋆⟨ C ⟩ k) , k , sk , refl

  extend→observable : Concrete.Extend → IsObservable Q
  IsObservable.proof (extend→observable ext) f ox with ext (_ , ox) f
  ... | (y , oy) , _ , k , sk , _ = y , k , oy , sk

  complete→transfer : IsComplete P Q → Abstract.Transfer
  complete→transfer comp x = IsComplete.proof comp {o = x}

  transfer→complete : Abstract.Transfer → IsComplete P Q
  IsComplete.proof (transfer→complete tr) {o = x} = tr x

  forward→transfer : Forward → Concrete.Transfer
  forward→transfer fw x f sf with fw x f sf
  ... | oy , sh = (_ , oy) , f , sh , refl , refl

  transfer→forward : Concrete.Transfer → Forward
  transfer→forward tr x f sf with tr x f sf
  ... | (y , oy) , g , sh , p , q = subst result (λ i → p i , q i) (oy , sh)
    where
    result : (Σ[ z ∈ Category.ob C ] C [ x .fst , z ]) → Type ℓ
    result (z , u) = Σ[ oz ∈ isObservable z ] P (Functor.F-hom Φ {x} {z , oz} u)

 -- Without a shared middle policy the two sufficient inclusions reverse.
 -- Composition.MiddleCompatible takes Q to R. Here we need R to Q.
 module OvershootCompatibility {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C)
    (P : Test A) (Q R : Test M) where
  module W = LiftingComposition U L

  Compatible = Composition.MiddleCompatible U L R Q

  accepts : Compatible → Diagrams.Forward U P Q → W.AcceptsOvershoot P R
  accepts incl fw m t st = fw m t (incl t st)

  compose-prefix : Compatible → W.ClosedOvershoot P →
    Diagrams.Forward U P Q → Lifting.IsPrefixComplete U P →
    Lifting.IsPrefixComplete L R → Lifting.IsPrefixComplete (U I⋆ L) P
  compose-prefix incl closed fw =
    W.prefix-compose P R (accepts incl fw) closed

 -- Simplicity witnesses need not be unique. For proposition-valued tests
 -- these are precisely the closure laws of a wide subcategory.
 record SimpleSystem : Type (ℓ-suc ℓ) where
  field
   base : System {ℓ}
   simple : Test base
   ids : ∀ {x} → simple (Category.id base {x})
   closed : ∀ {x y z} (f : base [ x , y ]) (g : base [ y , z ]) →
     simple f → simple g → simple (f ⋆⟨ base ⟩ g)
 open SimpleSystem

 private variable
  A M C : SimpleSystem

 Arrow : SimpleSystem → SimpleSystem → Type (ℓ-suc ℓ)
 Arrow X Y = Span (base X) (base Y)

 -- Each pair uses Extend on one leg and Transfer on the other.
 -- The two middle tests coincide because the middle system is shared.
 PrefixForward : Arrow A C → Type ℓ
 PrefixForward {A} {C} f =
   Lifting.IsPrefixComplete f (simple A) ×
   Diagrams.Forward f (simple A) (simple C)

 RecoverComplete : Arrow A C → Type ℓ
 RecoverComplete {A} {C} f =
   Impl.Implementation.IsObservable f (simple C) ×
   Impl.Implementation.IsComplete f (simple A) (simple C)

 prefix-id : PrefixForward {A} {A} identity
 prefix-id {A} = Identity.prefix-complete (base A) (simple A) (ids A) ,
   DiagramIdentity.forward (base A) (simple A)

 recover-id : RecoverComplete {A} {A} identity
 recover-id {A} = Identity.observable (base A) (simple A) (ids A) ,
   Identity.complete (base A) (simple A)

 -- Lower overshoot travels UP via upper Forward. Concatenate in A.
 prefix-seq : {f : Arrow A M} {g : Arrow M C} →
   PrefixForward {A} {M} f → PrefixForward {M} {C} g →
   PrefixForward {A} {C} (seq f g)
 prefix-seq {A} {M} {C} {f} {g} (w , u) (v , l) =
   LiftingComposition.prefix-compose f g (simple A) (simple M)
     u (closed A) w v ,
   DiagramComposition.forward-compose f g (simple A) (simple M) (simple C) u l

 -- Upper recovery travels DOWN via lower IsComplete. Concatenate in C.
 recover-seq : {f : Arrow A M} {g : Arrow M C} →
   RecoverComplete {A} {M} f → RecoverComplete {M} {C} g →
   RecoverComplete {A} {C} (seq f g)
 recover-seq {A} {M} {C} {f} {g} (o , u) (r , l) =
   Composition.observable-compose f g (λ _ s → s) (closed C) o r l ,
   Composition.complete-compose f g (λ _ s → s) u l

 -- Keep the witnesses above for computation. Only membership in the
 -- subcategory is truncated, so two choices of suffix do not distinguish
 -- arrows. Unit and associativity paths then come from the underlying spans.
 module Restrict {k} (P : ∀ {X Y} → Arrow X Y → Type k)
   (unit : ∀ {X} → P {X} {X} identity)
   (compose : ∀ {X Y Z} {f : Arrow X Y} {g : Arrow Y Z} →
     P {X} {Y} f → P {Y} {Z} g → P {X} {Z} (seq f g)) where

  category : WildCat (ℓ-suc ℓ) (ℓ-max (ℓ-suc ℓ) k)
  category .WildCat.ob = SimpleSystem
  category .WildCat.Hom[_,_] X Y = Σ[ f ∈ Arrow X Y ] ∥ P {X} {Y} f ∥₁
  category .WildCat.id {X} = identity , ∣ unit {X} ∣₁
  category .WildCat._⋆_ {X} {Y} {Z} (f , p) (g , q) = seq f g ,
    rec2 squash₁ (λ u v → ∣ compose {X} {Y} {Z} {f} {g} u v ∣₁) p q
  category .WildCat.⋆IdL (f , _) = Σ≡Prop (λ _ → squash₁) (left f)
  category .WildCat.⋆IdR (f , _) = Σ≡Prop (λ _ → squash₁) (right f)
  category .WildCat.⋆Assoc (f , _) (g , _) (h , _) = Σ≡Prop (λ _ → squash₁) (assoc f g h)

 PrefixCompleteImplementations = Restrict.category
   (λ {X} {Y} → PrefixForward {X} {Y})
   (λ {X} → prefix-id {X})
   (λ {X} {Y} {Z} {f} {g} → prefix-seq {X} {Y} {Z} {f} {g})

 ObservableImplementations = Restrict.category
   (λ {X} {Y} → RecoverComplete {X} {Y})
   (λ {X} → recover-id {X})
   (λ {X} {Y} {Z} {f} {g} → recover-seq {X} {Y} {Z} {f} {g})
