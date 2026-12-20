{-
  Liveness on every trace and liveness on every rooted productive
  family imply each other. Unfolding selects one trace in a family.
  Other members of the family may never occur on that trace.
-}
module Towers.Liveness.Trace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Progress.Base using (Progress)
open import Towers.Trace
open import Towers.Liveness.Base
open import Towers.Comma

open Progress using (isProgress)

module _ {ℓ} {C : Computation {ℓ}} {x : Category.ob C}
         {progress : Progress C ℓ} where
  private
    Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]

  module _ (t : Trace C x progress) where
    open Trace t

    -- Keep the index even when two prefixes have the same composite transition.
    Occurs : AcceptableFuture C x
    Occurs {y} f = Σ[ n ∈ ℕ ] Path Arr (state n , prefix n) (y , f)

    occursId : Occurs (Category.id C)
    occursId = zero , sym (ΣPathP (initial , toPathP refl))

    productiveTrace : Productive C x progress Occurs
    productiveTrace f (n , p) =
      subst Extend p (state (suc n) , step n , advances n , suc n , refl)
      where
      Extend : Arr → Type ℓ
      Extend (y , u) = Σ[ z ∈ Category.ob C ] Σ[ g ∈ C [ y , z ] ]
        isProgress progress g × Occurs (u ⋆⟨ C ⟩ g)

  module Unfold (future : AcceptableFuture C x) (root : future (Category.id C))
                (next : Productive C x progress future) where
    private
      visit : (n : ℕ) → Σ[ y ∈ Category.ob C ] Σ[ f ∈ C [ x , y ] ] future f
      visit zero = x , Category.id C , root
      visit (suc n) =
        let y , f , t = visit n
            z , g , _ , u = next f t
        in z , (f ⋆⟨ C ⟩ g) , u

    trace : Trace C x progress
    trace .Trace.state n = visit n .fst
    trace .Trace.initial = refl
    trace .Trace.step n = next (visit n .snd .fst) (visit n .snd .snd) .snd .fst
    trace .Trace.advances n =
      next (visit n .snd .fst) (visit n .snd .snd) .snd .snd .fst

    private
      agrees : (n : ℕ) → Trace.prefix trace n ≡ visit n .snd .fst
      agrees zero = substRefl {B = λ y → C [ x , y ]} (Category.id C)
      agrees (suc n) = cong (λ f → f ⋆⟨ C ⟩ Trace.step trace n) (agrees n)

    included : ∀ {y} {f : C [ x , y ]} → Occurs trace f → future f
    included (n , p) = subst (λ a → future (a .snd))
      (cong (λ f → visit n .fst , f) (sym (agrees n)) ∙ p)
      (visit n .snd .snd)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (abstractProgress : Progress A ℓ)
         (concreteProgress : Progress C ℓ) where
  open DirectionalView I

  StrongTraceLiveness : Type ℓ
  StrongTraceLiveness = (x : W.ob) (t : Trace C (concreteState x) concreteProgress) →
    Hit I abstractProgress x (Occurs t)

  strongTraceLiveness :
    (StrongLiveness I abstractProgress concreteProgress → StrongTraceLiveness) ×
    (StrongTraceLiveness → StrongLiveness I abstractProgress concreteProgress)
  strongTraceLiveness .fst live x t =
    live x (Occurs t) (occursId t) (productiveTrace t)
  strongTraceLiveness .snd live x future root next =
    let module U = Unfold {C = C} {x = concreteState x} {progress = concreteProgress}
                          future root next
        y , f , occurrence , p = live x U.trace
    in y , f , U.included occurrence , p

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C)
         (P : Progress A ℓ) (Q : Progress C ℓ) where
  TraceLiveness : Type ℓ
  TraceLiveness = StrongTraceLiveness (commaCompose I (idImpl C)) P Q

  traceLiveness : (Liveness I P Q → TraceLiveness) ×
                  (TraceLiveness → Liveness I P Q)
  traceLiveness = strongTraceLiveness (commaCompose I (idImpl C)) P Q
