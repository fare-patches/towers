{-
  A result indexed by the state reached after a small transition.
  Sequencing can change the budget. For a single composition-closed
  test with propositional evidence, the Kleisli laws follow from the
  category laws. States and results can have higher paths.
-}
module Towers.Skew.Lag where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test

module _ {ℓ} (C : Computation {ℓ}) where
  private
    module C = Category C
    variable
      P Q : C.ob → Type ℓ
      x : C.ob

  After : Test C → (C.ob → Type ℓ) → C.ob → Type ℓ
  After S P x = Σ[ y ∈ C.ob ] Σ[ f ∈ C [ x , y ] ] S f × P y

  now : (S : Test C) → (∀ {y} → S (C.id {y})) → P x → After S P x
  now S ids p = _ , C.id , ids , p

  bind : {S T U : Test C} → ComposableTests {C = C} S T U →
    After S P x → (∀ y → P y → After T Q y) → After U Q x
  bind join (y , f , sf , p) k with k y p
  ... | z , g , tg , q = z , f C.⋆ g , join f g sf tg , q

module Laws {ℓ} (X : SimpleComputation {ℓ})
            (prop : ∀ {x y} (f : SimpleComputation.base X [ x , y ]) →
              isProp (SimpleComputation.simple X f)) where
  open SimpleComputation X
  private
    module C = Category base
    variable
      P Q R : C.ob → Type ℓ
      x : C.ob

    same : ∀ {x y} {f g : base [ x , y ]} {sf : simple f} {sg : simple g}
      (p : P y) → f ≡ g →
      Path (After base simple P x) (y , f , sf , p) (y , g , sg , p)
    same {sf = sf} {sg} p e i =
      _ , e i , isProp→PathP (λ j → prop (e j)) sf sg i , p

    pure : P x → After base simple P x
    pure {P = P} = now base {P = P} simple idSimple

    seq : After base simple P x →
      (∀ y → P y → After base simple Q y) → After base simple Q x
    seq = bind base {S = simple} {T = simple} {U = simple} composeSimple

  leftUnit : (p : P x) (k : ∀ y → P y → After base simple Q y) →
    seq (pure p) k ≡ k x p
  leftUnit {x = x} p k with k x p
  ... | y , f , sf , q = same q (C.⋆IdL f)

  rightUnit : (u : After base simple P x) → seq u (λ _ → pure) ≡ u
  rightUnit (_ , f , _ , p) = same p (C.⋆IdR f)

  assoc : (u : After base simple P x)
    (k : ∀ y → P y → After base simple Q y)
    (h : ∀ z → Q z → After base simple R z) →
    seq (seq u k) h ≡ seq u (λ y p → seq (k y p) h)
  assoc (y , f , _ , p) k h with k y p
  ... | z , g , _ , q with h z q
  ... | _ , r , _ , v = same v (C.⋆Assoc f g r)
