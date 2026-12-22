# Towers review checklist

Read the first unchecked file in sections 1 and 2. Every local Agda
import comes earlier in the list. Sections 3 and 4 can wait.

- Check a file once we have discussed it in this pass. A successful typecheck alone leaves it open.
- A plain link indicates a file that only re-exports other modules. Review its exports with the preceding group.
- When we merge, move or demote a file, update the list and keep the review decision with the surviving code.

## 1. Simple (direct) implementations

### The bridge and its two views

- [x] [Journey](Towers/Journey.agda)
- [x] [Implementation](Towers/Implementation.agda)

Removed `Structural.agda`. Use Cubical’s functor and span properties directly.

### Interpreting concrete runs

- [x] [Interpretability.Base](Towers/Interpretability/Base.agda)
- [x] [Interpretability.Properties](Towers/Interpretability/Properties.agda)
- [x] [Interpretability](Towers/Interpretability.agda) — Re-exports Base and Properties.

### Observing and realizing states and transitions

- [x] [Test](Towers/Test.agda)
- [x] [Crossability](Towers/Crossability.agda) — Reaching a departure point and carrying out a Home request Away.
- [x] [Return](Towers/Return.agda) — Returning after work Away, including any permitted continuation.
- [x] [Observability](Towers/Observability.agda)
- [x] [Realizability](Towers/Realizability.agda)
- [ ] [Composition](Towers/Composition.agda) — When do observability and weak realizability survive ordinary span composition?

## 2. Skew implementations

### The bridge and its observation and realization points

- [x] [Skew.Base](Towers/Skew/Base.agda) — Includes the two crossing spans and their inclusions into the bridge.
- [x] [Skew.Composition](Towers/Skew/Composition.agda) — Build the composite bridge and its observation and realization points.
- [ ] [Skew.Comparison](Towers/Skew/Comparison.agda) — Complete a skew roundtrip to a regular run by eliminating slack.

### Slack and totality

- [ ] [Skew.Slack](Towers/Skew/Slack.agda) — Next observation and previous realization, with separate availability and uniqueness laws.
- [ ] [Comma](Towers/Comma.agda) — Used by skew totality, slack and liveness.
- [ ] [Skew.Totality](Towers/Skew/Totality.agda) — Choose a departure from every input.
- [ ] [Skew.Slack.Span](Towers/Skew/Slack/Span.agda)
- [ ] [Skew.Slack.Properties](Towers/Skew/Slack/Properties.agda)

### Interpretability

- [ ] [Skew.Interpretability.Strong](Towers/Skew/Interpretability/Strong.agda)
- [ ] [Skew.Interpretability](Towers/Skew/Interpretability.agda) — Restrict to R → O, then check which hypotheses composition uses.

### Public interface

- [ ] [Skew](Towers/Skew.agda)

### The category of implementations

- [ ] [Category](Towers/Category.agda)

## 3. Additional properties (deferred)

Resume at `Progress.Base`. Its definitions have been revised and still need review.

### Progress, traces and liveness

- [ ] [Progress.Base](Towers/Progress/Base.agda)
- [ ] [Progress.Measure](Towers/Progress/Measure.agda)
- [ ] [Progress.Atomic](Towers/Progress/Atomic.agda)
- [ ] [Progress.Properties](Towers/Progress/Properties.agda)
- [Progress](Towers/Progress.agda)
- [ ] [Liveness.Base](Towers/Liveness/Base.agda)
- [ ] [Liveness.Trace](Towers/Liveness/Trace.agda) — Includes Trace and the two formulations of liveness.
- [ ] [Liveness.Properties](Towers/Liveness/Properties.agda)
- [ ] [Liveness.Bounds.Base](Towers/Liveness/Bounds/Base.agda)
- [ ] [Liveness.Bounds.Properties](Towers/Liveness/Bounds/Properties.agda)
- [Liveness.Bounds](Towers/Liveness/Bounds.agda)
- [Liveness](Towers/Liveness.agda)

## 4. Optional reading

### Sequencing advances within one computation

- [ ] [Experiments.After](Towers/Experiments/After.agda) — Sequence budgeted searches and compare them with Departures.

### Lifting and conversion

- [x] [Experiments.Lifting](Towers/Experiments/Lifting.agda)

### Parallel composition

- [ ] [Experiments.Parallel.Base](Towers/Experiments/Parallel/Base.agda)
- [ ] [Experiments.Parallel.Properties](Towers/Experiments/Parallel/Properties.agda)
- [Experiments.Parallel](Towers/Experiments/Parallel.agda)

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
- [ ] [Counterexamples.Fixtures.Events](Towers/Counterexamples/Fixtures/Events.agda)
- [ ] [Counterexamples.Fixtures.Return](Towers/Counterexamples/Fixtures/Return.agda)
- [ ] [Counterexamples.Fixtures.TwoFlags](Towers/Counterexamples/Fixtures/TwoFlags.agda)

### Examples

- [ ] [Examples.Categories](Towers/Examples/Categories.agda)
- [ ] [Examples.ObservationWitnesses](Towers/Examples/ObservationWitnesses.agda)
- [ ] [Examples.Resumption](Towers/Examples/Resumption.agda)
- [ ] [Examples.Residual](Towers/Examples/Residual.agda)
- [ ] [Examples.DisjointSafePoints](Towers/Examples/DisjointSafePoints.agda)
- [ ] [Examples.ObservationPolicies](Towers/Examples/ObservationPolicies.agda)

### Counterexamples

- [ ] [Counterexamples.ObservationWitnesses](Towers/Counterexamples/ObservationWitnesses.agda)
- [ ] [Counterexamples.Confusion](Towers/Counterexamples/Confusion.agda)
- [ ] [Counterexamples.MissingLift](Towers/Counterexamples/MissingLift.agda)
- [ ] [Counterexamples.Omission](Towers/Counterexamples/Omission.agda)
- [ ] [Counterexamples.Overshoot](Towers/Counterexamples/Overshoot.agda)
- [ ] [Counterexamples.Skipped](Towers/Counterexamples/Skipped.agda)
- [ ] [Counterexamples.Parity](Towers/Counterexamples/Parity.agda)
- [ ] [Counterexamples.TerminationSoundness](Towers/Counterexamples/TerminationSoundness.agda)
- [ ] [Counterexamples.BranchChoice](Towers/Counterexamples/BranchChoice.agda)
- [ ] [Counterexamples.ExactComposition](Towers/Counterexamples/ExactComposition.agda)
- [ ] [Counterexamples.IdentityLayer](Towers/Counterexamples/IdentityLayer.agda)
- [ ] [Counterexamples.SkewInterpretability](Towers/Counterexamples/SkewInterpretability.agda)

### Adjunction experiments

- [ ] [Experiments.Adjunction.Excursion](Towers/Experiments/Adjunction/Excursion.agda)
- [ ] [Experiments.Adjunction.Excursion.Properties](Towers/Experiments/Adjunction/Excursion/Properties.agda)
- [ ] [Experiments.Adjunction.Budget](Towers/Experiments/Adjunction/Budget.agda)
- [ ] [Experiments.Adjunction.Base](Towers/Experiments/Adjunction/Base.agda)
- [ ] [Experiments.Adjunction.Functors](Towers/Experiments/Adjunction/Functors.agda)
- [ ] [Experiments.Adjunction.AlignedAdjunction](Towers/Experiments/Adjunction/AlignedAdjunction.agda)
- [ ] [Experiments.Adjunction.AdjunctionComposition](Towers/Experiments/Adjunction/AdjunctionComposition.agda)
- [ ] [Experiments.Adjunction.InterpretationViaObservation](Towers/Experiments/Adjunction/InterpretationViaObservation.agda)
- [ ] [Experiments.Adjunction.SpanAdjunction](Towers/Experiments/Adjunction/SpanAdjunction.agda)
- [ ] [Experiments.Adjunction.Examples](Towers/Experiments/Adjunction/Examples.agda)
- [ ] [Experiments.Adjunction.IdentityLayer](Towers/Experiments/Adjunction/IdentityLayer.agda)
- [ ] [Experiments.Adjunction.TerminationSoundness](Towers/Experiments/Adjunction/TerminationSoundness.agda)

`Towers/Everything.agda` is generated by the build. Skip it during review.
