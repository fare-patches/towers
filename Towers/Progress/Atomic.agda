{-
  An atomic step can cease to be atomic when extended. Containing a
  designated step survives extension on either side. Count occurrences
  in a factorization, allowing arbitrary transitions between them.
-}
module Towers.Progress.Atomic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Categories.Category
open import Towers.Implementation using (Computation)
open import Towers.Progress.Base using (Progress)
open import Towers.Test using (Test)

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
    (n : ℕ) → Progress C ℓ
  atomicProgress exclude n .Progress.isProgress = ContainsAtLeast (suc n)
  atomicProgress exclude n .Progress.idIsNotProgress
    (a , b , p , g , q , _ , step , eq) =
    exclude (a , b , p , g , q , tt* , step , eq)
  atomicProgress exclude n .Progress.transˡ = prepend (suc n)
  atomicProgress exclude n .Progress.transʳ = append (suc n)
