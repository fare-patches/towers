{-
  Can we sequence two searches within a budget? Suppose we wait
  for a complete record, inspect its length, then decide how many
  more records to read. Both advances happen in one computation.
  The combined transition must pass the combined test.

  After keeps the result at the state where we obtained it.
  For a single test admitting identities and composition, with
  propositional evidence, now and bind satisfy the monad laws.
  For crossings, afterPrefixIso shows why the simpler Departures
  representation suffices in Skew.Totality.
-}
module Towers.Experiments.After where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Crossability using (Departures)
open import Towers.Journey
open import Towers.Test

module _ {ℓ} (C : Computation {ℓ}) where
  private
    module C = Category C
    variable
      P Q : C.ob → Type ℓ
      x : C.ob

  -- In computation C, P y is the type of result wanted at state y.
  -- Starting at x, we reach y by f, show that f passes the simplicity
  -- test S, and supply a result at y.
  After : Test C → (C.ob → Type ℓ) → C.ob → Type ℓ
  After S P x = Σ[ y ∈ C.ob ] Σ[ f ∈ C [ x , y ] ] S f × P y

  -- If we already have p at x, ids lets us use the identity as the slack.
  now : (S : Test C) → (∀ {y} → S (C.id {y})) → P x → After S P x
  now S ids p = _ , C.id , ids , p

  -- After f reaches y with result p, the continuation k takes y and p
  -- and returns q of type Q z after a further transition g from y to z.
  -- Given evidence sf that f passes S and tg that g passes T, join
  -- shows that f ⋆ g passes U. The combined budget may be larger.
  bind : {S T U : Test C} → ComposableTests {C = C} S T U →
    After S P x → (∀ y → P y → After T Q y) → After U Q x
  bind join (y , f , sf , p) k with k y p
  ... | z , g , tg , q = z , f C.⋆ g , join f g sf tg , q

-- The Kleisli laws specialize bind to a single test closed under
-- composition. The assumption prop makes the evidence of simplicity
-- irrelevant when comparing results. States and results may have
-- higher paths.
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

-- Specialize the result to a crossing at the state just reached.
module _ {ℓ} {Home Away : Computation {ℓ}} where
  AfterPrefix : Journey Home Away → Test Home → Category.ob Home → Type ℓ
  AfterPrefix I S = After Home S (Journey.Destinations I)

module _ {ℓ} {A C : Computation {ℓ}} where
  module _ (I : Journey A C) (S : Test A) (a : Category.ob A) where
    private
      open Journey I
      open Iso

      step : Category.ob A → Category.ob A → Type ℓ
      step b c = Σ[ f ∈ A [ b , c ] ] S f

    -- AfterPrefix names the endpoint b separately. Departures uses
    -- the home state of x directly. Move f and its evidence along p.
    afterPrefixIso : Iso (AfterPrefix I S a) (Departures I S a)
    afterPrefixIso .fun (b , f , sf , x , p) =
      x , subst (step a) (sym p) (f , sf)
    afterPrefixIso .inv (x , f , sf) = homeState x , f , sf , x , refl
    afterPrefixIso .sec (x , d) i = x , substRefl {B = step a} d i
    afterPrefixIso .ret (b , f , sf , x , p) i =
      let d = subst-filler (step a) (sym p) (f , sf) (~ i)
      in p i , d .fst , d .snd , x , λ j → p (i ∧ j)
