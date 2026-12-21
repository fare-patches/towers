{-
  A computation may have to advance before it can supply a result.
  We call that extra transition slack. A budget limits which
  transitions we allow. For instance, a debugger may need to
  finish a store before it can report the value of a variable.

  After packages the result together with the transition required
  to obtain it and evidence that this transition is simple enough.
  Such operations can be sequenced, each consuming part of an
  overall simplicity budget.

  When identities are simple, simplicity is closed under composition
  and its evidence is propositional, After gives a monad on state-indexed
  families. We prove the Kleisli laws without assuming that states
  or results form sets.
-}
module Towers.Skew.Slack where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Towers.Implementation
open import Towers.Test

-- No advance. Even when the two states agree, a transition
-- between them might still emit an event. Require the identity.
-- The endpoint path is part of the witness. When objects do not form
-- a set, distinct paths can identify f with the identity, so this test
-- need not be a proposition.
identitySlack : ∀ {ℓ} (C : Computation {ℓ}) → Test C
identitySlack C {x} {y} f =
  Σ[ p ∈ y ≡ x ] PathP (λ i → C [ x , p i ]) f (Category.id C)

module _ {ℓ} (C : Computation {ℓ}) where
  private
    module C = Category C
    variable
      P Q : C.ob → Type ℓ
      x : C.ob

  -- In computation C, P y is the type of result wanted at state y.
  -- Starting at x, we reach y by f, show that f passes the simplicity
  -- test S, and supply a result at y. For a debugger, P y could be
  -- the type of observation witnesses for y.
  After : Test C → (C.ob → Type ℓ) → C.ob → Type ℓ
  After S P x = Σ[ y ∈ C.ob ] Σ[ f ∈ C [ x , y ] ] S f × P y

  -- If we already have p at x, ids lets us use the identity as the slack.
  now : (S : Test C) → (∀ {y} → S (C.id {y})) → P x → After S P x
  now S ids p = _ , C.id , ids , p

  -- After f reaches y with result p, the continuation k takes y and p
  -- and returns q of type Q z after a further transition g from y to z.
  -- Given evidence sf that f passes S and tg that g passes T, join
  -- shows that f ⋆ g passes U. The combined budget may be larger.
  --
  -- For a state-indexed family of crossing witnesses, this is
  -- how we could flatten two successive input slack transitions into one.
  -- Slack.Span.totalAfterEquiv relates the witnesses at each
  -- state. Lifting bind and its laws to transitions between those
  -- witnesses would require a separate proof.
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
