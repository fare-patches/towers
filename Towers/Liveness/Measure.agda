{-
  We can measure progress by how much work a computation
  has accomplished. Each positive threshold gives us a
  corresponding notion of Progress.

  Sometimes we can compute a number, such as a byte count.
  Sometimes we can exhibit a decomposition of the transition
  containing at least n occurrences of some chosen atomic event.

  In either case, extending the computation at either end
  must preserve whatever progress we have already established.

  In particular, no decomposition of an identity transition
  may contain a counted event, lest doing nothing count
  as progress.

  A single transition may admit decompositions containing
  arbitrarily many counted events. For instance, sending the
  same notification twice may have the same effect as sending
  it once. See Examples.HaltedSoundness.
-}
module Towers.Liveness.Measure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Towers.Test using (Test)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ¬-<-zero)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)

-- A numerical measure gives thresholds by comparing with a bound.
record ProgressMeasure {ℓ} (C : Computation {ℓ}) : Type ℓ where
  no-eta-equality
  field
    measure : ∀ {x y} → C [ x , y ] → ℕ
    measureId : ∀ {x} → measure (Category.id C {x}) ≡ 0
    prepend : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure f ≤ measure (d ⋆⟨ C ⟩ f)
    append : ∀ {a b c} (d : C [ a , b ]) (f : C [ b , c ]) →
      measure d ≤ measure (d ⋆⟨ C ⟩ f)

  -- Index zero asks for at least one unit, as in atomicProgress.
  atLeast : ℕ → Progress C ℓ
  atLeast n .Progress.isProgress f = Lift ℓ (suc n ≤ measure f)
  atLeast n .Progress.idIsNotProgress {x} p =
    ¬-<-zero (subst (suc n ≤_) (measureId {x}) (lower p))
  atLeast n .Progress.transˡ d f p =
    lift (≤-trans (lower p) (prepend d f))
  atLeast n .Progress.transʳ d f p =
    lift (≤-trans (lower p) (append d f))

-- An atomic measure instead keeps the factorization. The whole
-- transition need not be atomic, only the steps we count.
module _ {ℓ} (C : Computation {ℓ}) (atomic : Test C) where
  private module C = Category C

  -- Split at the last selected occurrence. A witness supplies one
  -- decomposition even when other decompositions have different counts.
  ContainsAtLeast : ℕ → Test C
  ContainsAtLeast zero _ = Unit* {ℓ}
  ContainsAtLeast (suc n) {x} {y} f =
    Σ[ a ∈ C.ob ] Σ[ b ∈ C.ob ]
    Σ[ p ∈ C [ x , a ] ] Σ[ g ∈ C [ a , b ] ] Σ[ q ∈ C [ b , y ] ]
      ContainsAtLeast n p × atomic g × (((p C.⋆ g) C.⋆ q) ≡ f)

  addStep : ∀ {n x y z} {f : C [ x , y ]} (g : C [ y , z ]) →
    ContainsAtLeast n f → atomic g → ContainsAtLeast (suc n) (f C.⋆ g)
  addStep {f = f} g prev step =
    _ , _ , f , g , C.id , prev , step , C.⋆IdR _

  containsStep : ∀ {x y} (g : C [ x , y ]) → atomic g → ContainsAtLeast 1 g
  containsStep g step = _ , _ , C.id , g , C.id , tt* , step ,
    (C.⋆IdR _ ∙ C.⋆IdL g)

  prepend : ∀ n {x y z} (f : C [ x , y ]) (g : C [ y , z ]) →
    ContainsAtLeast n g → ContainsAtLeast n (f C.⋆ g)
  prepend zero f g _ = tt*
  prepend (suc n) f g (a , b , p , h , q , prev , step , eq) =
    a , b , (f C.⋆ p) , h , q , prepend n f p prev , step ,
    (cong (C._⋆ q) (C.⋆Assoc f p h) ∙ C.⋆Assoc f (p C.⋆ h) q ∙
     cong (f C.⋆_) eq)

  append : ∀ n {x y z} (f : C [ x , y ]) (g : C [ y , z ]) →
    ContainsAtLeast n f → ContainsAtLeast n (f C.⋆ g)
  append zero f g _ = tt*
  append (suc n) f g (a , b , p , h , q , prev , step , eq) =
    a , b , p , h , (q C.⋆ g) , prev , step ,
    (sym (C.⋆Assoc (p C.⋆ h) q g) ∙ cong (C._⋆ g) eq)

  -- Zero includes every identity. For positive thresholds it suffices
  -- to exclude even one occurrence in any factorization of an identity.
  atomicProgress : (∀ {x} → ContainsAtLeast 1 (C.id {x}) → ⊥) →
    ℕ → Progress C ℓ
  atomicProgress exclude n .Progress.isProgress = ContainsAtLeast (suc n)
  atomicProgress exclude n .Progress.idIsNotProgress
    (a , b , p , g , q , _ , step , eq) =
    exclude (a , b , p , g , q , tt* , step , eq)
  atomicProgress exclude n .Progress.transˡ = prepend (suc n)
  atomicProgress exclude n .Progress.transʳ = append (suc n)

-- Counting designated steps requires a chosen decomposition.
-- Two decompositions of the same transition may give different counts.
module _ {ℓ} where
  open Progress using (isProgress)

  module Count (C : Computation {ℓ}) (step : Test C)
               (x : Category.ob C) where
    data Segment : ℕ → {y : Category.ob C} → C [ x , y ] → Type ℓ where
      start : Segment zero (Category.id C)
      next : ∀ {n y z} {f : C [ x , y ]} (s : Segment n f)
        (g : C [ y , z ]) → step g → Segment (suc n) (f ⋆⟨ C ⟩ g)

    private Arr = Σ[ y ∈ Category.ob C ] C [ x , y ]
    -- At records which prefix ends at a boundary of this decomposition.
    At : ∀ {n y} {f : C [ x , y ]} → Segment n f → ∀ {z} → C [ x , z ] → Type ℓ
    At start {z} u = Path Arr (x , Category.id C) (z , u)
    At (next {f = f} s g _) {z} u = Path Arr (_ , f ⋆⟨ C ⟩ g) (z , u) ⊎ At s u

    -- The end of the whole segment is always a supplied boundary.
    last : ∀ {n y} {f : C [ x , y ]} (s : Segment n f) → At s f
    last start = refl
    last (next _ _ _) = inl refl

  module _ (C : Computation {ℓ}) (atomic : Test C)
           (exclude : ∀ {x} → ContainsAtLeast C atomic 1
             (Category.id C {x}) → ⊥) where
    -- Each step contains a designated occurrence. Keep one per step.
    segment→contains : ∀ {n x y} {f : C [ x , y ]} →
      Count.Segment C (isProgress (atomicProgress C atomic exclude 0)) x n f →
      ContainsAtLeast C atomic n f
    segment→contains Count.start = tt*
    segment→contains (Count.next {n} {f = f} s g step) =
      let a , b , p , h , q , _ , t , e = step
          prev = append C atomic n f p (segment→contains s)
          more = addStep C atomic {n} {f = f ⋆⟨ C ⟩ p} h prev t
          eq = cong (λ u → u ⋆⟨ C ⟩ q) (Category.⋆Assoc C f p h) ∙
               Category.⋆Assoc C f (p ⋆⟨ C ⟩ h) q ∙ cong (λ u → f ⋆⟨ C ⟩ u) e
      in subst (ContainsAtLeast C atomic (suc n)) eq
           (append C atomic (suc n) ((f ⋆⟨ C ⟩ p) ⋆⟨ C ⟩ h) q more)
