# Towers review checklist

Read the first unchecked file in sections 1 and 2. Every local Agda
import comes earlier in the list. Sections 3 and 4 can wait.

- Check a file once we have discussed it in this pass. A successful typecheck alone leaves it open.
- For a module that only re-exports other modules, check its public imports. Review the imported files separately.
- When we merge, move or demote a file, update the list and keep the review decision with the surviving code.

## 1. Straight implementations and the shared bridge theory

### The bridge and its two views

- [x] [Journey](Towers/Journey.agda)
- [x] [Bridge](Towers/Bridge.agda)
- [x] [Straight.Base](Towers/Straight/Base.agda)

Removed `Structural.agda`. Use Cubical’s functor and span properties directly.

### Interpreting concrete runs

- [x] [Straight.Interpretability](Towers/Straight/Interpretability.agda)

### Observing and realizing states and transitions

- [x] [Test](Towers/Test.agda)
- [x] [Crossability](Towers/Crossability.agda)
- [x] [Return](Towers/Return.agda) — Returning after work Away, including any permitted continuation.
- [x] [Straight.Return](Towers/Straight/Return.agda)
- [x] [Straight.Observability](Towers/Straight/Observability.agda)
- [x] [Straight.Realizability](Towers/Straight/Realizability.agda)
- [x] [Straight.Composition](Towers/Straight/Composition.agda)
- [x] [Straight](Towers/Straight.agda)

## 2. Skew implementations

### The bridge and its observation and realization points

- [x] [Skew.Base](Towers/Skew/Base.agda)
- [x] [Skew.Composition](Towers/Skew/Composition.agda)

### Interpretability

- [x] [Skew.Interpretability](Towers/Skew/Interpretability.agda)

### Public interface

- [x] [Skew](Towers/Skew.agda)

### Comparing the two interfaces

- [x] [Straight.AsSkew](Towers/Straight/AsSkew.agda)

## 3. Additional properties

The original core review is complete. Recheck the shared composition proof and the new skew results, then resume at `Appendix.Totality`.

### Progress, traces and liveness

- [x] [Liveness.Progress](Towers/Liveness/Progress.agda) — Progress and its general laws.
- [x] [Liveness.Measure](Towers/Liveness/Measure.agda) — Numeric and event thresholds, counting steps and their boundaries.
- [x] [Skew.Progress](Towers/Skew/Progress.agda) — Running preservation under stacking and halting with observation slack.
- [x] [Straight.Progress](Towers/Straight/Progress.agda) — Exact halting and progress laws for straight implementations.
- [x] [Liveness.Base](Towers/Liveness/Base.agda) — Step liveness and progress from chosen starting points.
- [x] [Liveness.Trace](Towers/Liveness/Trace.agda) — Trace characterizations of step liveness and progress.
- [x] [Liveness.Atomic](Towers/Liveness/Atomic.agda) — Recover ordinary liveness by exposing one step at a time.
- [x] [Liveness.Bounds](Towers/Liveness/Bounds.agda) — Bounds on step liveness and progress.
- [x] [Liveness](Towers/Liveness.agda) — Shared interface for a bridge and its starting points.
- [ ] [Liveness.Composition](Towers/Liveness/Composition.agda) — Shared proofs extracted from Straight.Liveness.
- [ ] [Skew.Liveness](Towers/Skew/Liveness.agda) — Recheck stackLiveness and the two new results with a bound above and ordinary liveness below.
- [x] [Straight.Liveness](Towers/Straight/Liveness.agda) — Straight composition and identity laws. Shared proofs and skew stacking moved out after review.

## 4. Optional reading

### Appendix

- [x] [Appendix.ObservationEmbedding](Towers/Appendix/ObservationEmbedding.agda) — When the inclusion of observation points embeds objects.
- [ ] [Appendix.Totality](Towers/Appendix/Totality.agda) — Reach a crossing point from any state, even an unreachable one.
- [ ] [Appendix.BoundedObservability](Towers/Appendix/BoundedObservability.agda) — Add the two concrete costs of observing a straight composite.
- [ ] [Appendix.EarliestObservation](Towers/Appendix/EarliestObservation.agda) — Observe without ruling out any other observation. Derive split weak interpretability and prove composition.
- [ ] [Appendix.SkewComparison](Towers/Appendix/SkewComparison.agda) — Complete a skew roundtrip to a straight run by eliminating slack.
- [ ] [Appendix.SlackSpan](Towers/Appendix/SlackSpan.agda) — Include the advance to a crossing point in the span.
- [ ] [Appendix.Simulation](Towers/Appendix/Simulation.agda) — Compare simulation with exact realization and identify when slack preserves future choices.

### Inserting and removing identity layers

- [ ] [Experiments.SlackIdentity](Towers/Experiments/SlackIdentity.agda) — Optional comparisons with identity layers.

### Lifting and conversion

- [x] [Experiments.Lifting](Towers/Experiments/Lifting.agda)

### Parallel composition

- [ ] [Experiments.Parallel.Base](Towers/Experiments/Parallel/Base.agda)
- [ ] [Experiments.Parallel.Properties](Towers/Experiments/Parallel/Properties.agda)
- [x] [Experiments.Parallel](Towers/Experiments/Parallel.agda)

### Independent journeys

These modules allow the two directions to use different bridges.
Skew implementations and their composition do not depend on them.
The associativity proof here covers the two independent journeys. Associativity of the composite bridge remains open.

- [ ] [Experiments.Independent.Pair](Towers/Experiments/Independent/Pair.agda)
- [ ] [Experiments.Independent.Trips](Towers/Experiments/Independent/Trips.agda)
- [ ] [Experiments.Independent.WithSlack](Towers/Experiments/Independent/WithSlack.agda)
- [ ] [Experiments.Independent.SpotTrip](Towers/Experiments/Independent/SpotTrip.agda)
- [ ] [Experiments.Independent.BoundedTrips](Towers/Experiments/Independent/BoundedTrips.agda)
- [ ] [Experiments.Independent.BoundedSpotTrips](Towers/Experiments/Independent/BoundedSpotTrips.agda)
- [ ] [Experiments.Independent.SlackImplementation](Towers/Experiments/Independent/SlackImplementation.agda)
- [ ] [Experiments.Independent.Associativity](Towers/Experiments/Independent/Associativity.agda)

### Shared fixtures

- [ ] [Examples.Fixtures.Chain](Towers/Examples/Fixtures/Chain.agda)
- [ ] [Examples.Fixtures.Residual](Towers/Examples/Fixtures/Residual.agda)
- [ ] [Examples.Fixtures.Events](Towers/Examples/Fixtures/Events.agda)
- [ ] [Examples.Fixtures.Return](Towers/Examples/Fixtures/Return.agda)
- [ ] [Examples.Fixtures.TwoFlags](Towers/Examples/Fixtures/TwoFlags.agda)

### Examples

- [ ] [Examples.Endpoints](Towers/Examples/Endpoints.agda)
- [ ] [Examples.Trivial](Towers/Examples/Trivial.agda)
- [ ] [Examples.TurnCount](Towers/Examples/TurnCount.agda)
- [ ] [Examples.Categories](Towers/Examples/Categories.agda) — Includes the forgetful comparison from Category.
- [ ] [Examples.ObservationWitnesses](Towers/Examples/ObservationWitnesses.agda)
- [ ] [Examples.Resumption](Towers/Examples/Resumption.agda)
- [ ] [Examples.Residual](Towers/Examples/Residual.agda)
- [ ] [Examples.DisjointCrossingPoints](Towers/Examples/DisjointCrossingPoints.agda)
- [ ] [Examples.ObservationPolicies](Towers/Examples/ObservationPolicies.agda)
- [ ] [Examples.Confusion](Towers/Examples/Confusion.agda)
- [ ] [Examples.MissingLift](Towers/Examples/MissingLift.agda)
- [ ] [Examples.Omission](Towers/Examples/Omission.agda)
- [ ] [Examples.Overshoot](Towers/Examples/Overshoot.agda)
- [ ] [Examples.Skipped](Towers/Examples/Skipped.agda)
- [ ] [Examples.Parity](Towers/Examples/Parity.agda)
- [ ] [Examples.AtomicSteps](Towers/Examples/AtomicSteps.agda) — Two concrete ticks implement one abstract instruction.
- [ ] [Examples.HaltedSoundness](Towers/Examples/HaltedSoundness.agda)
- [ ] [Examples.BranchChoice](Towers/Examples/BranchChoice.agda)
- [ ] [Examples.ExactComposition](Towers/Examples/ExactComposition.agda)
- [ ] [Examples.IdentityLayer](Towers/Examples/IdentityLayer.agda)
- [ ] [Examples.SkewInterpretability](Towers/Examples/SkewInterpretability.agda)

- [ ] [Examples](Towers/Examples.agda) — Index by computational question.

`Towers/Everything.agda` is generated by the build. Skip it during review.
