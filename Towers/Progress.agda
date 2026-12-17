module Towers.Progress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Towers.Implementation
open import Towers.Climbing
open import Cubical.Data.Sum using (_⊎_; inl; inr)

module _ {ℓ} where
 open Impl {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ} {ℓ}

 module Motion (X : Category ℓ ℓ) (D : Advancement X ℓ) where
  open Advancement D
  Enabled : Category.ob X → Type ℓ
  Enabled x = Σ[ y ∈ Category.ob X ] Σ[ f ∈ X [ x , y ] ] isAdvancing f
  Terminal : Category.ob X → Type ℓ
  Terminal x = Enabled x → ⊥

  -- Following an arrow from a terminal state still leaves us terminal.
  terminal-after : ∀ {x y} → X [ x , y ] → Terminal x → Terminal y
  terminal-after f stop (z , g , adv) = stop (z , (f ⋆⟨ X ⟩ g) , transˡ f g adv)

 module Progress {A C : Category ℓ ℓ} (I : Implementation A C)
   (DA : Advancement A ℓ) (DC : Advancement C ℓ) where
  open Implementation _ _ I
  module P = Motion A DA
  module Q = Motion C DC
  module AA = Advancement DA
  module CC = Advancement DC

  PreservesObservation = ∀ {x y} (f : C [ x , y ]) →
    (CC.isAdvancing f → ⊥) → isObservable x → isObservable y

  IsColive = (x : O.ob) {z : Category.ob C} → C [ x .fst , z ] → Q.Terminal z →
    Σ[ oz ∈ isObservable z ] P.Terminal (Φ ⟅ z , oz ⟆)

  IsRelevant = (x : O.ob) → P.Enabled (Φ ⟅ x ⟆) →
    {z : Category.ob C} (f : C [ x .fst , z ]) →
    Σ[ y ∈ O.ob ] Σ[ g ∈ C [ z , y .fst ] ]
      CC.isAdvancing (f ⋆⟨ C ⟩ g) × AA.isAdvancing (Functor.F-hom Φ {x} {y} (f ⋆⟨ C ⟩ g))

  PreservesAdvance = Properties.AdvancePreserving I AA.isAdvancing CC.isAdvancing

  relevant→advance : IsRelevant → PreservesAdvance
  relevant→advance rel x {a} h ph with rel x (a , h , ph) (Category.id C)
  ... | y , g , cg , ag = y , (Category.id C ⋆⟨ C ⟩ g) , cg , ag

  -- Terminality alone supplies no observation witness for the endpoint.
  TerminalObservable = (x : O.ob) {z : Category.ob C} →
    C [ x .fst , z ] → Q.Terminal z → isObservable z

  advance→colive : TerminalObservable → PreservesAdvance → IsColive
  advance→colive obs adv x {z} f stop = oz , noStep
    where
    oz = obs x f stop
    noStep : P.Terminal (Φ ⟅ z , oz ⟆)
    noStep (_ , h , ph) with adv (z , oz) h ph
    ... | y , g , cg , _ = stop (y .fst , g , cg)

  relevant→colive : TerminalObservable → IsRelevant → IsColive
  relevant→colive obs rel = advance→colive obs (relevant→advance rel)

  -- A recovery suffix out of a terminal state cannot advance.
  -- Reflection, in the reverse direction to PreservesObservation, suffices.
  ReflectsObservation = ∀ {x y} (f : C [ x , y ]) →
    (CC.isAdvancing f → ⊥) → isObservable y → isObservable x

  terminal-observable : IsObservable → ReflectsObservation → TerminalObservable
  terminal-observable recover back x f stop with IsObservable.proof recover f (x .snd)
  ... | y , g , oy , _ = back g (λ pg → stop (y , g , pg)) oy

  -- The recovered meaning must still admit progress, or the prefix
  -- must already have achieved progress at both levels.
  ProgressOrEnabled = (x y : O.ob) (u : O.Hom[ x , y ]) →
    P.Enabled (Φ ⟅ x ⟆) →
    (CC.isAdvancing u × AA.isAdvancing (Functor.F-hom Φ {x} {y} u)) ⊎ P.Enabled (Φ ⟅ y ⟆)

  recover→relevant : IsObservable → ProgressOrEnabled → PreservesAdvance → IsRelevant
  recover→relevant recov keep adv x pa f with IsObservable.proof recov f (x .snd)
  ... | y , g , oy , _ with keep x (y , oy) (f ⋆⟨ C ⟩ g) pa
  ... | inl both = (y , oy) , g , both
  ... | inr (a , h , ph) with adv (y , oy) h ph
  ... | w , k , ck , ak = w , (g ⋆⟨ C ⟩ k) , CC.transˡ f _ (CC.transˡ g k ck) ,
    subst AA.isAdvancing
      (sym (Functor.F-seq Φ {x} {y , oy} {w} (f ⋆⟨ C ⟩ g) k) ∙
       cong (Functor.F-hom Φ {x} {w}) (Category.⋆Assoc C f g k))
      (AA.transˡ _ _ ak)


 module ProgressComposition {A M C : Category ℓ ℓ} (U : Implementation A M) (L : Implementation M C)
   (DA : Advancement A ℓ) (DM : Advancement M ℓ) (DC : Advancement C ℓ) where
  module High = Progress U DA DM
  module Low = Progress L DM DC
  module Both = Progress (U I∘ L) DA DC
  module H = Implementation _ _ U
  module B = Implementation _ _ L

  colive-compose : High.IsColive → Low.IsColive → Both.IsColive
  colive-compose hi lo (x , lx , ux) {z} f stop with lo (x , lx) f stop
  ... | lz , middle with hi (_ , ux) (Functor.F-hom B.Φ {x , lx} {z , lz} f) middle
  ... | uz , top = (lz , uz) , top
