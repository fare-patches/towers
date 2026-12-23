{-
  Liveness can equivalently be expressed in terms of infinite
  execution traces. If every step of an infinite concrete trace
  makes progress, some finite prefix must account for abstract
  progress, allowing for slack in the ordinary case.

  The prefixes of a trace form a productive family. Conversely,
  the evidence of productivity supplies everything we need to
  construct an infinite trace within the family.

  For StrongStepPreservation and StrongLiveness, use the designated
  concrete steps as the trace boundaries. Grouping several steps
  together may hide one of these boundaries. See Liveness.Atomic.
-}
module Towers.Liveness.Trace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
import Cubical.Relation.Binary.InfiniteChain as Infinite
open import Towers.Bridge
open import Towers.Test using (Test)
open import Towers.Liveness.Progress using (Progress)
open import Towers.Liveness.Base

open Progress using (isProgress)

-- Accumulate the concrete transition from x as the chain advances.
private
  module Steps {ℓ} (C : Computation {ℓ}) (x : Category.ob C) (Q : Test C) where
    Step : Category.ob C → Category.ob C → Type ℓ
    Step y z = Σ[ g ∈ C [ y , z ] ] Q g
    open Infinite.Accumulate Step x (λ y → C [ x , y ]) (Category.id C)
      (λ f g → f ⋆⟨ C ⟩ g .fst) public

-- Keep each step and its index. Different prefixes may compose
-- to the same transition, even at different times.
record Trace {ℓ} (C : Computation {ℓ}) (x : Category.ob C)
             (atomic : Test C)
             : Type ℓ where
  no-eta-equality
  field
    state : ℕ → Category.ob C
    initial : x ≡ state zero
    step : (n : ℕ) → C [ state n , state (suc n) ]
    advances : (n : ℕ) → atomic (step n)

  chain : Infinite.Chain (Steps.Step C x atomic) x
  chain .Infinite.Chain.state = state
  chain .Infinite.Chain.initial = initial
  chain .Infinite.Chain.step n = step n , advances n

  prefix = Steps.prefix C x atomic chain

module _ {ℓ} {C : Computation {ℓ}} {x : Category.ob C}
         {atomic : Test C} where
  private module S = Steps C x atomic

  module _ (t : Trace C x atomic) where
    -- Keep the index even when two prefixes have the same composite transition.
    Occurs : AcceptableFuture C x
    Occurs {y} f = S.Occurs (Trace.chain t) y f

    occursId : Occurs (Category.id C)
    occursId = S.starts (Trace.chain t)

    productiveTrace : Productive C x atomic Occurs
    productiveTrace f p =
      let z , (g , q) , u = S.extend (Trace.chain t) f p in z , g , q , u

  module Unfold (future : AcceptableFuture C x) (root : future (Category.id C))
                (next : Productive C x atomic future) where
    private
      module U = S.Unfold (λ y f → future {y} f) root
        (λ f p → let z , g , q , u = next f p in z , (g , q) , u)
      module T = Infinite.Chain U.chain

    trace : Trace C x atomic
    trace .Trace.state = T.state
    trace .Trace.initial = T.initial
    trace .Trace.step n = T.step n .fst
    trace .Trace.advances n = T.step n .snd

    included : ∀ {y} {f : C [ x , y ]} → Occurs trace f → future f
    included {y} {f} = U.included {y} {f}

-- The same proof works for either choice of starting points,
-- including starts that carry outstanding concrete work.
module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         (P : Test A) (Q : Test C) (x : Bridge.B.ob I) where
  open Bridge I

  TraceLivenessAt : Type ℓ
  TraceLivenessAt = (t : Trace C (concreteState x) Q) → Accomplishment I P x (Occurs t)

  traceAt : (StrongStepPreservationAt I P Q x → TraceLivenessAt) ×
            (TraceLivenessAt → StrongStepPreservationAt I P Q x)
  traceAt .fst live t = live (Occurs t) (occursId t) (productiveTrace t)
  traceAt .snd live future root next =
    let module U = Unfold {C = C} {x = concreteState x} {atomic = Q} future root next
        y , f , occurrence , p = live U.trace
    in y , f , U.included occurrence , p

module TracesFrom {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open From I depart

  module _ (P : Test A) (Q : Test C) where

    StepTracePreservation : Type ℓ
    StepTracePreservation = (r : D) → TraceLivenessAt I P Q (depart r)

    stepTracePreservation : (StrongStepPreservation P Q → StepTracePreservation) ×
                            (StepTracePreservation → StrongStepPreservation P Q)
    stepTracePreservation .fst live r = fst (traceAt I P Q (depart r)) (live r)
    stepTracePreservation .snd live r = snd (traceAt I P Q (depart r)) (live r)

  -- Strong liveness is the same theorem with progress as the goal.
  StrongTraceLiveness : Progress A ℓ → Test C → Type ℓ
  StrongTraceLiveness P = StepTracePreservation (isProgress P)

  strongTraceLiveness : (P : Progress A ℓ) (Q : Test C) →
    (StrongLiveness P Q → StrongTraceLiveness P Q) ×
    (StrongTraceLiveness P Q → StrongLiveness P Q)
  strongTraceLiveness P = stepTracePreservation (isProgress P)

  module _ (P : Progress A ℓ) (Q : Progress C ℓ) where
    TraceLiveness : Type ℓ
    TraceLiveness = (s : Start) → TraceLivenessAt withSlack (isProgress P) (isProgress Q) (start s)

    traceLiveness : (Liveness P Q → TraceLiveness) × (TraceLiveness → Liveness P Q)
    traceLiveness .fst live s = fst (traceAt withSlack (isProgress P) (isProgress Q) (start s)) (live s)
    traceLiveness .snd live s = snd (traceAt withSlack (isProgress P) (isProgress Q) (start s)) (live s)
