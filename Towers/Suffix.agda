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
open import Towers.Climbing
open import Towers.Lifting
open import Towers.Laws
open import Towers.Diagrams
open import Towers.Identity

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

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
 module Comparison {A C : Category ℓ ℓ} (I : Implementation A C) where
  open Implementation _ _ I
  j = FullInclusion C isObservable
  module Abstract = Legs Φ j isSimpleA-hom isSimpleC-hom
  module Concrete = Legs j Φ isSimpleC-hom isSimpleA-hom
  PrefixComplete = Lifting.IsPrefixComplete I
  Forward = Diagrams.Forward I isSimpleA-hom isSimpleC-hom

  -- Prefix completeness already has the exact shape of Extend on Φ.
  prefix-law : PrefixComplete ≡ Abstract.Extend
  prefix-law = refl

  observable→extend : IsObservable → Concrete.Extend
  observable→extend obs x f with IsObservable.proof obs f (x .snd)
  ... | y , k , oy , sk = (y , oy) , (f ⋆⟨ C ⟩ k) , k , sk , refl

  extend→observable : Concrete.Extend → IsObservable
  IsObservable.proof (extend→observable ext) f ox with ext (_ , ox) f
  ... | (y , oy) , _ , k , sk , _ = y , k , oy , sk

  complete→transfer : IsComplete → Abstract.Transfer
  complete→transfer comp x = IsComplete.proof comp {o = x}

  transfer→complete : Abstract.Transfer → IsComplete
  IsComplete.proof (transfer→complete tr) {o = x} = tr x

  forward→transfer : Forward → Concrete.Transfer
  forward→transfer fw x f sf with fw x f sf
  ... | oy , sh = (_ , oy) , f , sh , refl , refl

  transfer→forward : Concrete.Transfer → Forward
  transfer→forward tr x f sf with tr x f sf
  ... | (y , oy) , g , sh , p , q = subst result (λ i → p i , q i) (oy , sh)
    where
    result : (Σ[ z ∈ Category.ob C ] C [ x .fst , z ]) → Type ℓ
    result (z , u) = Σ[ oz ∈ isObservable z ] isSimpleA-hom (Functor.F-hom Φ {x} {z , oz} u)

 -- Without a shared middle policy the two sufficient inclusions reverse.
 -- Compare Composition.MiddleCompatible, which maps U.simpleC to L.simpleA.
 module OvershootCompatibility {A M C : Category ℓ ℓ}
    (U : Implementation A M) (L : Implementation M C) where
  module High = Implementation _ _ U
  module Low = Implementation _ _ L
  module W = LiftingComposition U L

  Compatible = ∀ {x y} (t : M [ x , y ]) →
    Low.isSimpleA-hom t → High.isSimpleC-hom t

  accepts : Compatible → Comparison.Forward U → W.AcceptsOvershoot
  accepts incl fw m t st = fw m t (incl t st)

  compose-prefix : Compatible → W.ClosedOvershoot → Comparison.Forward U →
    Comparison.PrefixComplete U → Comparison.PrefixComplete L →
    Comparison.PrefixComplete (U I∘ L)
  compose-prefix incl closed fw = W.prefix-compose (accepts incl fw) closed

 -- Simplicity witnesses need not be unique. For proposition-valued tests
 -- these are precisely the closure laws of a wide subcategory.
 record SimpleSystem : Type (ℓ-suc ℓ) where
  field
   base : System {ℓ}
  open System base public
  field
   ids : ∀ {x} → simple (Category.id cat {x})
   closed : ∀ {x y z} (f : cat [ x , y ]) (g : cat [ y , z ]) →
     simple f → simple g → simple (f ⋆⟨ cat ⟩ g)
 open SimpleSystem

 private variable
  A M C : SimpleSystem

 Arrow : SimpleSystem → SimpleSystem → Type (ℓ-suc ℓ)
 Arrow X Y = Span (base X) (base Y)

 -- Each pair uses Extend on one leg and Transfer on the other.
 -- The two middle tests coincide because the middle system is shared.
 PrefixForward : Arrow A C → Type ℓ
 PrefixForward f =
   Comparison.PrefixComplete (realize f) × Comparison.Forward (realize f)

 RecoverComplete : Arrow A C → Type (ℓ-suc ℓ)
 RecoverComplete f = Impl.Implementation.IsObservable (realize f) ×
                     Impl.Implementation.IsComplete (realize f)

 prefix-id : PrefixForward {A} {A} identity
 prefix-id {A} = Identity.prefix-complete (base A) (ids A) ,
   DiagramIdentity.forward (base A) (simple A)

 recover-id : RecoverComplete {A} {A} identity
 recover-id {A} = Identity.observable (base A) (ids A) , Identity.complete (base A)

 -- Lower overshoot travels UP via upper Forward. Concatenate in A.
 prefix-seq : {f : Arrow A M} {g : Arrow M C} →
   PrefixForward {A} {M} f → PrefixForward {M} {C} g →
   PrefixForward {A} {C} (seq f g)
 prefix-seq {A} {M} {C} {f} {g} (w , u) (v , l) =
   LiftingComposition.prefix-compose (realize f) (realize g) u (closed A) w v ,
   DiagramComposition.forward-compose (realize f) (realize g) (simple A) (simple M) (simple C) u l

 -- Upper recovery travels DOWN via lower IsComplete. Concatenate in C.
 recover-seq : {f : Arrow A M} {g : Arrow M C} →
   RecoverComplete {A} {M} f → RecoverComplete {M} {C} g → RecoverComplete {A} {C} (seq f g)
 recover-seq {A} {M} {C} {f} {g} (o , u) (r , l) =
   Composition.observable-compose (realize f) (realize g) (λ _ s → s) (closed C) o r l ,
   Composition.complete-compose (realize f) (realize g) (λ _ s → s) u l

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
