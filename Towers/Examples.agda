{-
  Look up a question here. Each topic brings together the models
  that illustrate it. A model used only there lives beside its proofs.
  Fixtures holds the machines and spans shared across topics.

  For example, Fixtures.Parity defines three clocks. Liveness asks
  when we can see them advance, Progress asks whether they can still
  advance, and DeltaLens asks whether batching requests matters.
-}
module Towers.Examples where

-- What can we reconstruct from a concrete run?

-- An event may have no explanation or several. A dancer's turn
-- counts may disagree. Even a core dump admits strong interpretation.
import Towers.Examples.Interpretability
-- An extra bit can distinguish witnesses to the same answer.
-- Reading a flag at different times can change the answer itself.
import Towers.Examples.ObservationUniqueness
-- A fixed roundtrip can have a unique interpretation even when a snapshot
-- of the concrete computation admits two meanings.
import Towers.Examples.SkewInterpretability

-- Which explanations can we commit to before seeing the future?

-- A private stop can preserve traces yet violate HaltedSoundness.
-- Waiting lets us account for the digit when the machine stops.
import Towers.Examples.Prophecy
-- Discharge a prediction while retaining the reply the machine forgot.
import Towers.Examples.RememberedReply
-- A later read can refute either ordering of two overlapping writes.
import Towers.Examples.OverlappingWrites

-- Can we resume where we stopped?

-- Exact realization may leave a representation out of reach.
-- With extra work we can overshoot the last observation point.
import Towers.Examples.Realizability
-- Memory lets two toggles cancel. One tick of slack lets us batch
-- requests consistently even when only even ticks are available.
import Towers.Examples.DeltaLens
-- Two and three steps give a mutual implementation at the endpoints,
-- even though the bridge fails simulation at the first internal step.
import Towers.Examples.Endpoints
-- Resuming at the observed value may require setting an initialization flag.
-- FreshStart separates resuming after observation from starting a program.
import Towers.Examples.Resumption
-- PrematureChoice shows how committing to a branch can prevent even
-- two identity lenses from honoring a later request when stacked.
import Towers.Examples.BranchChoice
-- Extra work may satisfy the next request or accumulate indefinitely
-- while every visible request is still matched in both directions.
import Towers.Examples.Residual

-- What can go wrong when we stack two implementations?

-- In MissingLift the upper layer needs a step the lower cannot take.
-- In Parallel two independent tasks lose opposite crossings at once.
import Towers.Examples.Observability
-- Requiring agreement on the intermediate state can eliminate every crossing.
import Towers.Examples.ExactComposition
-- Enlarging the simulation relation works for Parity. In InterruptedReply
-- no relation can preserve both input choices after a silent commitment.
import Towers.Examples.ForwardSimulation
-- With slack we can cross both ways even when the layers never synchronize.
import Towers.Examples.DisjointCrossingPoints
-- Even an identity layer can allow extra work that changes the answer.
import Towers.Examples.IdentityLayer

-- When does concrete activity tell us anything about abstract progress?

-- In Parity both layers preserve the ability to run, but their
-- straight composite loses it. The skew stack recovers it.
import Towers.Examples.Progress
-- In EliminatedWork the compiler removes the only instruction.
-- No straight implementation that represents the initial state
-- is halt-sound.
import Towers.Examples.Halting
-- AtomicSteps shows how grouping ticks hides safe points. Skipped
-- jumps over the only place to report progress. In Parity the two
-- layers never share another safe point after zero.
import Towers.Examples.Liveness

-- Which choices matter when comparing implementations?

-- The answer depends on whether comparisons must preserve the chosen
-- representations of states, the chosen runs, or both.
import Towers.Examples.Categories
