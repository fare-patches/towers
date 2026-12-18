module Towers.Identity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing
open import Towers.Spans using (asSpan)
open import Towers.Structural using (IsSound; module FromImplementation)

open import Towers.Lifting
open import Towers.Observation
open import Towers.Progress
open import Towers.Runs
open import Towers.Bounds
open import Towers.Laws

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 open import Cubical.Data.Sum using (inl; inr; _⊎_)
 module Identity (X : System {ℓ}) where
  self = identity {X = X}
  open Implementation _ _ self
  open Lifting self
  open Properties self
  open Runs self
  open Bounds self
  open Observation self

  sound : IsSound (asSpan self)
  sound = FromImplementation.sound self (λ _ → isPropUnit*)

  total : SplitTotal
  total x = (x , tt*) , refl

  locallyTotal : SplitLocallyTotal
  locallyTotal x y h = h , refl

  complete : (P : Test X) → IsComplete P P
  IsComplete.proof (complete P) h sh = (_ , tt*) , h , sh , refl , refl

  cuts : Cuts
  cuts x y f u v p = (_ , tt*) , u , v , p , refl , refl

  bounded : (P : Test X) → IsBoundedlyLive P P
  bounded P x f pf = (_ , tt*) , f , Category.id X , Category.⋆IdR X f , pf

  uniform : (P : ℕ → Test X) → Uniform P P
  uniform P n = n , bounded (P n)

  strong-step : (P : Test X) → IsStronglyLive P P
  strong-step P x T i more with more (Category.id X) i
  ... | y , g , pg , tg = (y , tt*) , g , subst T (Category.⋆IdL X g) tg , pg

  live : (P : Test X) → IsLive P P
  live P = strong→live P P (strong-step P)

  module _ (simple : Test X) (ids : ∀ {x} → simple (Category.id X {x})) where
   observable : IsObservable simple
   IsObservable.proof observable f _ = _ , Category.id X , tt* , ids

   prefix-complete : IsPrefixComplete simple
   prefix-complete = complete→prefix simple ids
     (totalLocallyTotal→completeForAllTransitions (total , locallyTotal))

   bounded-observation : (B : Test X) →
     (∀ {x} → B (Category.id X {x})) → Bounded simple B
   bounded-observation B b x _ f = (_ , tt*) , Category.id X , ids , b

   -- All safe futures must agree modulo the chosen abstract equivalence.
   unique : (E : Category.ob X → Category.ob X → Type ℓ) →
     (∀ {x y z} (f : X [ x , y ]) (g : X [ x , z ]) →
       simple f → simple g → E y z) →
     IsStronglyObservable simple E
   unique E agree = observable , λ _ _ r s →
     agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)

  module _ (D : Progress X ℓ) where
   open Dynamics self D D
   progressPreserving : IsProgressPreserving
   progressPreserving x h ph = (_ , tt*) , h , ph , ph

   terminationSound : IsTerminationSound
   terminationSound x f stop = tt* , stop

   deadEndFree : (∀ {x y} (f : X [ x , y ]) →
     (AA.isProgress f → ⊥) → P.Enabled x → P.Enabled y) →
     (∀ {x y} (f : X [ x , y ]) →
       Cubical.Data.Sum._⊎_ (AA.isProgress f) (AA.isProgress f → ⊥)) →
     IsDeadEndFree
   deadEndFree stable dec x pa f with dec f
   ... | inl pf =
     (_ , tt*) , Category.id X , AA.transʳ f _ pf , AA.transʳ f _ pf
   ... | inr np with stable f np pa
   ... | y , g , pg = (y , tt*) , g , AA.transˡ f g pg , AA.transˡ f g pg
