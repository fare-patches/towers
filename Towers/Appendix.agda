module Towers.Appendix where

-- Crossing between computations

-- Reach a crossing from any state without retaining the run that got us there.
import Towers.Appendix.Totality
-- Factor local lifting into lifting transitions and changing representatives.
import Towers.Appendix.Lifting
-- Stop early enough to leave every other observation available.
import Towers.Appendix.EarliestObservation
-- Determine when observation points embed fully in the bridge.
import Towers.Appendix.ObservationEmbedding
-- Limit the effects of crossing and coming straight back.
import Towers.Appendix.ReturnCosts
-- Bound the cost of observing a straight composite.
import Towers.Appendix.BoundedObservability

-- Stacking and running side by side

-- Characterize maps into a skew bridge by two accounts and a common future.
import Towers.Appendix.SkewUniversal
-- Recover a straight run when the layers can synchronize again.
import Towers.Appendix.SkewComparison
-- Forgetting an identity layer can lose the point of interruption.
import Towers.Appendix.SlackIdentity
-- Recover a roundtrip from its endpoints and the lower bridge run.
import Towers.Appendix.RetainingSlack
-- Compose independent computations that cross at different times.
import Towers.Appendix.Parallel

-- Storing slack

-- Record how to reach a crossing point before the next request arrives.
import Towers.Appendix.SlackSpan
-- Bound how many requests can be met by work already done.
import Towers.Appendix.SpendingSlack
-- Keep both the observation and realization continuations in one bridge.
import Towers.Appendix.StoredContinuations

-- Batching requests

-- A delta lens chooses exact realizations that respect identities and batching.
import Towers.Appendix.DeltaLens
-- Extend chosen lifts of individual edges to all paths in a graph.
import Towers.Appendix.FreeEdits
-- Check the lens laws by identifying the runs a strategy selects.
import Towers.Appendix.LensLaws
-- Compose lenses through a shared intermediate state.
import Towers.Appendix.LensComposition
-- Honor requests after advancing and compose those choices through a skew stack.
import Towers.Appendix.ResidualLenses
-- Storing only identity advances preserves lens existence in both directions.
import Towers.Appendix.NoSlackLens

-- Matching transitions

-- Compare simulation in either direction with keeping the matching bridge run.
import Towers.Appendix.Simulation
-- Relate forward and backward compiler simulations to realization and observation.
import Towers.Appendix.CompCert
-- Compare all possible effects between the same public endpoints.
import Towers.Appendix.MutualImplementation
-- Explain finite runs with history, prophecy or a delayed observation.
import Towers.Appendix.Refinement
-- Choose legal sequential explanations that survive later extensions.
import Towers.Appendix.Linearizability
