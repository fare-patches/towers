-- Simple suffixes in the two legs of A ← O → C.
module Towers.Suffix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Spans
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.Homotopy
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Towers.Implementation
open import Towers.Lifting
open import Towers.Laws using (Span; identity; seq)
open import Towers.Diagrams
open import Towers.Identity

module _ {ℓ} where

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
   View.IsObservable f (simple C) ×
   View.IsComplete f (simple A) (simple C)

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
   Composition.observable-compose f g {simple M} {simple M} {simple C}
     (λ _ s → s) (closed C) o r l ,
   Composition.complete-compose f g {simple A} {simple M} {simple M}
     {simple C} (λ _ s → s) u l

 -- Both decorations retain all span comparisons. The witnesses live
 -- on the morphisms before passage to the homotopy category.
 prefix : Decoration (Spans ℓ ℓ) base (λ A B → PrefixForward {A} {B})
 prefix .Decoration.one A = prefix-id {A}
 prefix .Decoration.seq A B C {f} {g} = prefix-seq {A} {B} {C} {f} {g}

 recovery : Decoration (Spans ℓ ℓ) base (λ A B → RecoverComplete {A} {B})
 recovery .Decoration.one A = recover-id {A}
 recovery .Decoration.seq A B C {f} {g} = recover-seq {A} {B} {C} {f} {g}

 PrefixCompleteImplementations =
   homotopyCategory (decorated (Spans ℓ ℓ) base prefix)
 ObservableImplementations =
   homotopyCategory (decorated (Spans ℓ ℓ) base recovery)
