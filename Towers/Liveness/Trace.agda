{-
  A trace chooses one progressing step at a time. A productive
  family may offer many continuations. Why do both tests of
  liveness give the same guarantee?

  In one direction, use the prefixes of the trace as the family.
  In the other, unfold one trace using the supplied extensions.
  A hit on that trace is a hit in the family. We never need a
  trace that visits every branch.
-}
module Towers.Liveness.Trace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Base


open Progress using (isProgress)

-- Keep each step and its index. Different prefixes may compose
-- to the same transition, even at different times.
record Trace {ℓ} (C : Computation {ℓ}) (x : Category.ob C)
             (progress : Progress C ℓ)
             : Type ℓ where
  no-eta-equality
  field
    state : ℕ → Category.ob C
    initial : x ≡ state zero
    step : (n : ℕ) → C [ state n , state (suc n) ]
    advances : (n : ℕ) → isProgress progress (step n)

  prefix : (n : ℕ) → C [ x , state n ]
  prefix zero = subst (λ y → C [ x , y ]) initial (Category.id C)
  prefix (suc n) = prefix n ⋆⟨ C ⟩ step n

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

-- The same proof works for either choice of starting points,
-- including starts that carry outstanding machine work.
module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         (P : Progress A ℓ) (Q : Progress C ℓ) (x : Bridge.B.ob I) where
  open Bridge I

  TraceLivenessAt : Type ℓ
  TraceLivenessAt = (t : Trace C (concreteState x) Q) → Hit I P x (Occurs t)

  traceAt : (StrongLivenessAt I P Q x → TraceLivenessAt) ×
            (TraceLivenessAt → StrongLivenessAt I P Q x)
  traceAt .fst live t = live (Occurs t) (occursId t) (productiveTrace t)
  traceAt .snd live future root next =
    let module U = Unfold {C = C} {x = concreteState x} {progress = Q} future root next
        y , f , occurrence , p = live U.trace
    in y , f , U.included occurrence , p

module TracesFrom {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I)
         (P : Progress A ℓ) (Q : Progress C ℓ) where
  open From I depart

  StrongTraceLiveness : Type ℓ
  StrongTraceLiveness = (r : D) → TraceLivenessAt I P Q (depart r)

  strongTraceLiveness : (StrongLiveness P Q → StrongTraceLiveness) ×
                        (StrongTraceLiveness → StrongLiveness P Q)
  strongTraceLiveness .fst live r = fst (traceAt I P Q (depart r)) (live r)
  strongTraceLiveness .snd live r = snd (traceAt I P Q (depart r)) (live r)

  TraceLiveness : Type ℓ
  TraceLiveness = (s : Start) → TraceLivenessAt withSlack P Q (start s)

  traceLiveness : (Liveness P Q → TraceLiveness) × (TraceLiveness → Liveness P Q)
  traceLiveness .fst live s = fst (traceAt withSlack P Q (start s)) (live s)
  traceLiveness .snd live s = snd (traceAt withSlack P Q (start s)) (live s)
