{-
  If we are k instructions ahead, we can answer at most k successive
  requests for one instruction each without accounting for more work.

  More generally, suppose we can measure abstract work in whole
  units that add when requests are batched. Each positive request
  answered by a bridge run of size zero consumes at least one unit
  of stored slack. The bound holds however we choose the replies.

  We measure the abstract effect of each bridge run. To conclude
  that further abstract progress requires concrete progress, use
  ProgressPreservation for the chosen notions of progress.
  See Towers.Examples.DeltaLens.CountedToggles for a tight bound.
-}
module Towers.Appendix.SpendingSlack where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-trans; ≤-refl; ≤-reflexive; ≤-+ʳ; ≤-+ˡ)
open import Cubical.Categories.Category
open import Towers.Bridge
open import Towers.Appendix.SlackSpan using (withSlack)
open import Towers.Liveness.Measure using (module Count)
open import Towers.Test using (Test)

private
  -- Each step consumes at least one unit. Count from the last
  -- boundary backwards, keeping the unspent balance.
  countdown : ∀ {ℓ} (X : Computation {ℓ}) (step : Test X)
    (balance : Category.ob X → ℕ)
    (decrease : ∀ {x y} (g : X [ x , y ]) → step g → suc (balance y) ≤ balance x)
    (x : Category.ob X) {n : ℕ} {y : Category.ob X} {t : X [ x , y ]} →
    Count.Segment X step x n t → n + balance y ≤ balance x
  countdown X step balance decrease x Count.start = ≤-refl
  countdown X step balance decrease x (Count.next {n} {y} {z} s g pg) =
    ≤-trans (≤-reflexive (sym (+-suc n (balance z))))
      (≤-trans (≤-+ˡ (decrease g pg)) (countdown X step balance decrease x s))

module SpendingSlack {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
  (S : Test A) (size : ∀ {a b} → A [ a , b ] → ℕ)
  (add : ∀ {a b c} (f : A [ a , b ]) (g : A [ b , c ]) →
    size (f ⋆⟨ A ⟩ g) ≡ size f + size g) where
  private
    module W = Bridge (withSlack I S)
    module I = Bridge I

  -- Measure the advance already stored at this crossing.
  remaining : W.B.ob → ℕ
  remaining (((_ , _) , p) , _) = size p

  -- Measure the original bridge run by its abstract effect. A
  -- concrete transition of zero cost need not have zero effect.
  spends : Test W.B
  spends ((f , h) , _) = Lift ℓ ((1 ≤ size f) × (size (I.abstractTransition h) ≡ 0))

  -- The residual square gives size p + 0 = size f + size q.
  decreases : ∀ {x y} (t : W.B [ x , y ]) → spends {x} {y} t →
    suc (remaining y) ≤ remaining x
  decreases {((_ , p) , _)} {((_ , q) , _)} ((f , h) , square) (lift (pos , empty)) =
    ≤-trans (≤-+ʳ pos) (≤-reflexive
      (sym (add f q) ∙ cong size (sym square) ∙ add p (I.abstractTransition h)
       ∙ cong (size p +_) empty ∙ +-zero (size p)))

  -- Count the requests and the advance left after answering them.
  -- Together they cannot exceed the advance we started with.
  bound : (x : W.B.ob) {n : ℕ} {y : W.B.ob} {t : W.B [ x , y ]} →
    Count.Segment W.B (λ {a} {b} → spends {a} {b}) x n {y} t → n + remaining y ≤ remaining x
  bound = countdown W.B (λ {a} {b} → spends {a} {b})
    remaining (λ {a} {b} → decreases {a} {b})
