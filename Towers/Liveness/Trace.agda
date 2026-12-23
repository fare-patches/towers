{-
  Liveness can equivalently be expressed in terms of infinite
  execution traces. If every step of an infinite concrete trace
  makes progress, some finite prefix must account for abstract
  progress, allowing for slack in the ordinary case.

  The prefixes of a trace form a productive family. Conversely,
  the evidence of productivity supplies everything we need to
  construct an infinite trace within the family.

  Both arguments apply equally to Liveness and StrongLiveness.
-}
module Towers.Liveness.Trace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
import Cubical.Relation.Binary.InfiniteChain as Infinite
open import Towers.Bridge
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Base

open Progress using (isProgress)

-- Accumulate the concrete transition from x as the chain advances.
private
  module Steps {ℓ} (C : Computation {ℓ}) (x : Category.ob C) (Q : Progress C ℓ) where
    Step : Category.ob C → Category.ob C → Type ℓ
    Step y z = Σ[ g ∈ C [ y , z ] ] isProgress Q g
    open Infinite.Accumulate Step x (λ y → C [ x , y ]) (Category.id C)
      (λ f g → f ⋆⟨ C ⟩ g .fst) public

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

  chain : Infinite.Chain (Steps.Step C x progress) x
  chain .Infinite.Chain.state = state
  chain .Infinite.Chain.initial = initial
  chain .Infinite.Chain.step n = step n , advances n

  prefix = Steps.prefix C x progress chain

module _ {ℓ} {C : Computation {ℓ}} {x : Category.ob C}
         {progress : Progress C ℓ} where
  private module S = Steps C x progress

  module _ (t : Trace C x progress) where
    -- Keep the index even when two prefixes have the same composite transition.
    Occurs : AcceptableFuture C x
    Occurs {y} f = S.Occurs (Trace.chain t) y f

    occursId : Occurs (Category.id C)
    occursId = S.starts (Trace.chain t)

    productiveTrace : Productive C x progress Occurs
    productiveTrace f p =
      let z , (g , q) , u = S.extend (Trace.chain t) f p in z , g , q , u

  module Unfold (future : AcceptableFuture C x) (root : future (Category.id C))
                (next : Productive C x progress future) where
    private
      module U = S.Unfold (λ y f → future {y} f) root
        (λ f p → let z , g , q , u = next f p in z , (g , q) , u)
      module T = Infinite.Chain U.chain

    trace : Trace C x progress
    trace .Trace.state = T.state
    trace .Trace.initial = T.initial
    trace .Trace.step n = T.step n .fst
    trace .Trace.advances n = T.step n .snd

    included : ∀ {y} {f : C [ x , y ]} → Occurs trace f → future f
    included {y} {f} = U.included {y} {f}

-- The same proof works for either choice of starting points,
-- including starts that carry outstanding concrete work.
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
