-- Implementations admitting simple recovery and exact simple lifts.
module Towers.Suffix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Spans
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.Homotopy
open import Cubical.Categories.Span.Bicategory using (Spans)
open import Towers.Implementation
open import Towers.Laws using (Span; identity; seq)
open import Towers.Identity

module _ {ℓ} where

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

 RecoverComplete : Arrow A C → Type ℓ
 RecoverComplete {A} {C} f =
   View.IsObservable f (simple C) ×
   View.IsComplete f (simple A) (simple C)

 recover-id : RecoverComplete {A} {A} identity
 recover-id {A} = Identity.observable (base A) (simple A) (ids A) ,
   Identity.complete (base A) (simple A)

 -- Upper recovery travels DOWN via lower IsComplete. Concatenate in C.
 recover-seq : {f : Arrow A M} {g : Arrow M C} →
   RecoverComplete {A} {M} f → RecoverComplete {M} {C} g →
   RecoverComplete {A} {C} (seq f g)
 recover-seq {A} {M} {C} {f} {g} (o , u) (r , l) =
   Composition.observable-compose f g {simple M} {simple M} {simple C}
     (λ _ s → s) (closed C) o r l ,
   Composition.complete-compose f g {simple A} {simple M} {simple M}
     {simple C} (λ _ s → s) u l

 recovery : Decoration (Spans ℓ ℓ) base (λ A B → RecoverComplete {A} {B})
 recovery .Decoration.one A = recover-id {A}
 recovery .Decoration.seq A B C {f} {g} = recover-seq {A} {B} {C} {f} {g}

 ObservableImplementations =
   homotopyCategory (decorated (Spans ℓ ℓ) base recovery)
