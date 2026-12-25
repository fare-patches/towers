module Towers.Examples where

-- What can we reconstruct from a concrete run?
-- Even a core dump admits StrongInterpretability.
import Towers.Examples.Trivial
-- Reversing the span erases the count of complete turns.
import Towers.Examples.TurnCount
-- A bit of bridge memory lets two toggles cancel. With slack the dial
-- can instead stand still forever. CountedToggles shows why the third
-- request needs more work once two instructions of slack are spent.
import Towers.Examples.DeltaLens

-- The concrete computation can perform an event that the bridge never recorded.
import Towers.Examples.Omission
-- Erasing an event can lose its meaning or just the evidence for it.
import Towers.Examples.Confusion
-- An unused bit leaves every transition recoverable given its endpoints,
-- yet prevents us from recovering those endpoints from the concrete computation.
import Towers.Examples.ObservationWitnesses
-- Two ways of reading the same flag can each give a unique but different answer.
import Towers.Examples.ObservationPolicies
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

-- Two steps can implement three, or vice versa, with only the endpoints safe.
import Towers.Examples.Endpoints
-- Resuming at the observed value may require setting an initialization flag.
import Towers.Examples.Resumption
-- PrematureChoice shows how committing to a branch can prevent even
-- two identity lenses from honoring a later request when stacked.
import Towers.Examples.BranchChoice
-- Extra work may satisfy the next request or accumulate indefinitely
-- while every visible request is still matched in both directions.
import Towers.Examples.Residual

-- What can go wrong when we stack two implementations?

-- The upper layer needs a step the lower one cannot execute.
import Towers.Examples.MissingLift
-- Two independent tasks lose opposite crossings under straight stacking.
import Towers.Examples.Parallel
-- Running too far ahead can put the last observation out of reach.
import Towers.Examples.Overshoot
-- Requiring agreement on the intermediate state can eliminate every crossing.
import Towers.Examples.ExactComposition
-- With slack we can cross both ways even when the layers never synchronize.
import Towers.Examples.DisjointCrossingPoints
-- Even an identity layer can allow extra work that changes the answer.
import Towers.Examples.IdentityLayer

-- When does concrete activity tell us anything about abstract progress?

-- Grouping atomic steps can hide every subsequent safe point.
import Towers.Examples.AtomicSteps

-- Concrete ticks can continue forever without abstract progress.
import Towers.Examples.HaltedSoundness
-- A single transition can skip the only observable sign of progress.
import Towers.Examples.Skipped
-- Observations on odd and even ticks can stay out of phase forever,
-- yet the skew stack still guarantees a bound on progress.
-- Batching shows why one tick of slack suffices to honor edits consistently.
import Towers.Examples.Parity

-- Which choices matter when comparing implementations?

-- The answer depends on whether comparisons must preserve the chosen
-- representations of states, the chosen runs, or both.
import Towers.Examples.Categories
