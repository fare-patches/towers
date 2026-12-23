{-
  All three variants of Liveness can equivalently be expressed
  in terms of infinite execution traces.

  Every infinite concrete execution taking the designated steps
  must have a finite prefix accounting for the desired abstract
  accomplishment, allowing for slack in the ordinary case.

  The equivalence requires no axiom of choice. The evidence
  of productivity already supplies the next step.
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
    -- Keep the transition together with evidence that it passes Q.
    Step : Category.ob C → Category.ob C → Type ℓ
    Step y z = Σ[ g ∈ C [ y , z ] ] Q g
    open Infinite.Accumulate Step x (λ y → C [ x , y ]) (Category.id C)
      (λ f g → f ⋆⟨ C ⟩ g .fst) public

-- Keep each step and its index. Different prefixes may compose
-- to the same transition, even at different times.
record Trace {ℓ} (C : Computation {ℓ}) (x : Category.ob C)
             (stepTest : Test C)
             : Type ℓ where
  no-eta-equality
  field
    -- Where we are after n steps.
    state : ℕ → Category.ob C
    -- The trace starts at the prescribed departure x.
    initial : x ≡ state zero
    -- The transition from index n to the next index.
    step : (n : ℕ) → C [ state n , state (suc n) ]
    -- Each individual transition must pass the caller's test.
    advances : (n : ℕ) → stepTest (step n)

  -- View the trace as a chain of admissible steps.
  chain : Infinite.Chain (Steps.Step C x stepTest) x
  -- Pair each transition with its own evidence at the same index.
  chain .Infinite.Chain.state = state
  chain .Infinite.Chain.initial = initial
  chain .Infinite.Chain.step n = step n , advances n

  -- The prefix at index n is the composite of the first n steps.
  prefix = Steps.prefix C x stepTest chain

module _ {ℓ} {C : Computation {ℓ}} {x : Category.ob C}
         {stepTest : Test C} where
  private module S = Steps C x stepTest

  module _ (t : Trace C x stepTest) where
    -- Keep the index even when two prefixes have the same composite transition.
    Occurs : AcceptablePrefixes C x
    Occurs {y} f = S.Occurs (Trace.chain t) y f

    -- Every trace starts with the empty prefix at index zero.
    occursId : Occurs (Category.id C)
    -- Use the starting occurrence of the accumulated chain.
    occursId = S.starts (Trace.chain t)

    -- The occurrence tells us where to look for the next step, even
    -- when the same transition occurs several times with different successors.
    productiveTrace : Productive C x stepTest Occurs
    -- Extend at the supplied index and unpack the certified step.
    productiveTrace f p =
      let z , (g , q) , u = S.extend (Trace.chain t) f p in z , g , q , u

  -- Follow one execution through a possibly branching family.
  module Unfold (prefixes : AcceptablePrefixes C x) (root : prefixes (Category.id C))
                (next : Productive C x stepTest prefixes) where
    private
      module U = S.Unfold (λ y f → prefixes {y} f) root
        (λ f p → let z , g , q , u = next f p in z , (g , q) , u)
      module T = Infinite.Chain U.chain

    -- Start with the empty prefix and repeatedly take the step
    -- supplied by next for the prefix constructed so far.
    trace : Trace C x stepTest
    trace .Trace.state = T.state
    trace .Trace.initial = T.initial
    trace .Trace.step n = T.step n .fst
    trace .Trace.advances n = T.step n .snd

    -- Every prefix we reach this way belongs to the original family.
    included : ∀ {y} {f : C [ x , y ]} → Occurs trace f → prefixes f
    -- Unfolding starts at root and next preserves membership at each step.
    included {y} {f} = U.included {y} {f}

module _ {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         (P : Test A) (Q : Test C) (x : Bridge.B.ob I) where
  open Bridge I

  -- On every trace of Q-steps from the concrete state of x, exhibit
  -- a finite prefix and a bridge run from x that accounts for it
  -- and accomplishes the abstract goal P.
  TraceLivenessAt : Type ℓ
  TraceLivenessAt = (t : Trace C (concreteState x) Q) → Accomplishment I P x (Occurs t)

  -- At a fixed departure, liveness on all traces and liveness on all
  -- productive families imply each other.
  traceAt : (StrongStepLivenessAt I P Q x → TraceLivenessAt) ×
            (TraceLivenessAt → StrongStepLivenessAt I P Q x)
  -- Use the occurrences of a trace as a productive family. Conversely,
  -- unfold one branch of the family and use included to bring the
  -- accomplishment back. Other branches need never be explored.
  traceAt .fst live t = live (Occurs t) (occursId t) (productiveTrace t)
  traceAt .snd live prefixes root next =
    let module U = Unfold {C = C} {x = concreteState x} {stepTest = Q} prefixes root next
        y , f , occurrence , p = live U.trace
    in y , f , U.included occurrence , p

module TracesFrom {ℓ} {A C : Computation {ℓ}} (I : Bridge A C)
         {D : Type ℓ} (depart : D → Bridge.B.ob I) where
  open From I depart

  module _ (P : Test A) (Q : Test C) where

    -- Require the goal P on every trace of Q-steps from every departure.
    StrongStepTraceLiveness : Type ℓ
    StrongStepTraceLiveness = (r : D) → TraceLivenessAt I P Q (depart r)

    -- Both formulations reach the abstract goal exactly at a concrete
    -- step boundary.
    strongStepTraceLiveness :
      (StrongStepLiveness P Q → StrongStepTraceLiveness) ×
      (StrongStepTraceLiveness → StrongStepLiveness P Q)
    -- Apply traceAt separately at each departure.
    strongStepTraceLiveness .fst live r = fst (traceAt I P Q (depart r)) (live r)
    strongStepTraceLiveness .snd live r = snd (traceAt I P Q (depart r)) (live r)

  -- Strong liveness is the same theorem with progress as the goal.
  StrongTraceLiveness : Progress A ℓ → Test C → Type ℓ
  StrongTraceLiveness P = StrongStepTraceLiveness (isProgress P)

  -- Taking abstract progress as the goal leaves the caller free
  -- to choose which concrete steps delimit the prefixes.
  strongTraceLiveness : (P : Progress A ℓ) (Q : Test C) →
    (StrongLiveness P Q → StrongTraceLiveness P Q) ×
    (StrongTraceLiveness P Q → StrongLiveness P Q)
  -- Specialize the step result to the abstract progress test.
  strongTraceLiveness P = strongStepTraceLiveness (isProgress P)

  module _ (P : Progress A ℓ) (Q : Progress C ℓ) where
    -- The trace starts at departure. Abstract progress may occur
    -- partway through one of its concrete steps.
    TraceLiveness : Type ℓ
    TraceLiveness = (r : D) (t : Trace C (Bridge.concreteState I (depart r)) (isProgress Q)) →
      Accomplishment I (isProgress P) (depart r) (PrefixOf C _ (Occurs t))

    -- The two formulations still agree when the accomplishment may
    -- fall between the supplied concrete boundaries.
    traceLiveness : (Liveness P Q → TraceLiveness) × (TraceLiveness → Liveness P Q)
    -- Transfer the occurrence of the supplied boundary. The bridge
    -- run and the slack leading to that boundary stay the same.
    traceLiveness .fst live r t = live r (Occurs t) (occursId t) (productiveTrace t)
    traceLiveness .snd live r T root next =
      let module U = Unfold {C = C} {x = Bridge.concreteState I (depart r)}
                       {stepTest = isProgress Q} T root next
          y , g , (z , f , e , occurrence , eq) , p = live r U.trace
      in y , g , (z , f , e , U.included occurrence , eq) , p
