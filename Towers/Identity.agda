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
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 open import Cubical.Data.Sum using (inl; inr; _⊎_)
 module Identity (X : System {ℓ}) where
  open System X
  self = realize (identity {X = X})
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

  complete : IsComplete
  IsComplete.proof complete h sh = (_ , tt*) , h , sh , refl , refl

  cuts : Cuts
  cuts x y f u v p = (_ , tt*) , u , v , p , refl , refl

  bounded : (P : Test cat) → IsBoundedlyLive P P
  bounded P x f pf = (_ , tt*) , f , Category.id cat , Category.⋆IdR cat f , pf

  uniform : (P : ℕ → Test cat) → Uniform P P
  uniform P n = n , bounded (P n)

  strong-step : (P : Test cat) → IsStronglyLive P P
  strong-step P x T i more with more (Category.id cat) i
  ... | y , g , pg , tg = (y , tt*) , g , subst T (Category.⋆IdL cat g) tg , pg

  live : (P : Test cat) → IsLive P P
  live P = strong→live P P (strong-step P)

  module _ (ids : ∀ {x} → simple (Category.id cat {x})) where
   observable : IsObservable
   IsObservable.proof observable f _ = _ , Category.id cat , tt* , ids

   prefix-complete : IsPrefixComplete
   prefix-complete = complete→prefix ids
     (totalLocallyTotal→completeForAllTransitions (total , locallyTotal))

   bounded-observation : (B : Test cat) →
     (∀ {x} → B (Category.id cat {x})) → Bounded B
   bounded-observation B b x _ f = (_ , tt*) , Category.id cat , ids , b

   -- All safe futures must agree modulo the chosen abstract equivalence.
   unique : (E : Category.ob cat → Category.ob cat → Type ℓ) →
     (∀ {x y z} (f : cat [ x , y ]) (g : cat [ x , z ]) →
       simple f → simple g → E y z) →
     IsStronglyObservable E
   unique E agree = observable , λ _ _ r s →
     agree (r .snd .fst) (s .snd .fst) (r .snd .snd) (s .snd .snd)

  module _ (D : Progress cat ℓ) where
   open Dynamics self D D
   progressPreserving : IsProgressPreserving
   progressPreserving x h ph = (_ , tt*) , h , ph , ph

   terminationSound : IsTerminationSound
   terminationSound x f stop = tt* , stop

   deadEndFree : (∀ {x y} (f : cat [ x , y ]) →
     (AA.isProgress f → ⊥) → P.Enabled x → P.Enabled y) →
     (∀ {x y} (f : cat [ x , y ]) →
       Cubical.Data.Sum._⊎_ (AA.isProgress f) (AA.isProgress f → ⊥)) →
     IsDeadEndFree
   deadEndFree stable dec x pa f with dec f
   ... | inl pf =
     (_ , tt*) , Category.id cat , AA.transʳ f _ pf , AA.transʳ f _ pf
   ... | inr np with stable f np pa
   ... | y , g , pg = (y , tt*) , g , AA.transˡ f g pg , AA.transˡ f g pg
