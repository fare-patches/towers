# Towers review checklist

Read the first unchecked file in sections 1 and 2. Every local Agda
import comes earlier in the list. Sections 3 and 4 can wait.

- Check a file once we have discussed it in this pass. A successful typecheck alone leaves it open.
- For a module that only re-exports other modules, check its public imports. Review the imported files separately.
- When we merge, move or demote a file, update the list and keep the review decision with the surviving code.

## 1. Straight implementations and the shared bridge theory

### The bridge and its two views

- [x] [Journey](Towers/Journey.agda)
- [ ] [Bridge](Towers/Bridge.agda)
- [ ] [Straight.Base](Towers/Straight/Base.agda)
  Header — Say that we can resume at the same bridge state.

Removed `Structural.agda`. Use Cubical’s functor and span properties directly.

### Interpreting concrete runs

- [ ] [Straight.Interpretability.Base](Towers/Straight/Interpretability/Base.agda)
  Header only — Fix both endpoints in the dancer example. Distinguish mere existence from what can still be recovered.
- [x] [Straight.Interpretability.Properties](Towers/Straight/Interpretability/Properties.agda)
- [x] [Straight.Interpretability](Towers/Straight/Interpretability.agda) — Re-exports Base and Properties.

### Observing and realizing states and transitions

- [ ] [Test](Towers/Test.agda)
  Header only — Lead with what a simplicity test constrains.
- [ ] [Crossability](Towers/Crossability.agda)
  Header only — Introduce the request and the two tests earlier.
- [ ] [Return](Towers/Return.agda) — Returning after work Away, including any permitted continuation.
  Header only — Lead with what we can account for on returning Home.
- [ ] [Straight.Return](Towers/Straight/Return.agda)
  Header — Explain what we gain by allowing every bridge state at both ends.
- [x] [Straight.Observability](Towers/Straight/Observability.agda)
- [x] [Straight.Realizability](Towers/Straight/Realizability.agda)
- [ ] [Straight.Composition](Towers/Straight/Composition.agda)
  Header only — See whether the two examples can be shortened while keeping the different hypotheses clear.
- [x] [Straight](Towers/Straight.agda)

## 2. Skew implementations

### The bridge and its observation and realization points

- [ ] [Skew.Base](Towers/Skew/Base.agda)
  Header only — Recheck the distinction now that the conversion lives in Straight.AsSkew.
- [ ] [Skew.Composition](Towers/Skew/Composition.agda)
  Header only — Lead with reconciliation through a common future.

### Interpretability

- [x] [Skew.Interpretability](Towers/Skew/Interpretability.agda)

### Public interface

- [x] [Skew](Towers/Skew.agda)

### Comparing the two interfaces

- [ ] [Straight.AsSkew](Towers/Straight/AsSkew.agda)

## 3. Additional properties (deferred)

Resume at `Progress.Base`. Its definitions have been revised and still need review.

### Progress, traces and liveness

- [ ] [Progress.Base](Towers/Progress/Base.agda)
  Header — Explain why progress survives prefixing and suffixing and what this rules out. Shorten the packet example.
- [ ] [Progress.Measure](Towers/Progress/Measure.agda) — Numeric and atomic thresholds.
  Header — Explain why no factorization of an identity may contain a counted event.
- [ ] [Progress.Properties](Towers/Progress/Properties.agda)
  Header — Make Observability explicit. Consider moving SkewHalting to Skew.Progress.
- [ ] [Straight.Progress](Towers/Straight/Progress.agda) — Exact halting and progress laws for straight implementations.
- [x] [Progress](Towers/Progress.agda)
- [ ] [Straight.Liveness.Base](Towers/Straight/Liveness/Base.agda)
  Header — Distinguish some qualifying boundary from a particular event and from the ability to stop there.
- [ ] [Straight.Liveness.Trace](Towers/Straight/Liveness/Trace.agda) — Includes Trace and the two formulations of liveness.
- [ ] [Straight.Liveness.Properties](Towers/Straight/Liveness/Properties.agda)
  Header — Explain what the comma composite remembers about unfinished work.
- [ ] [Skew.Liveness](Towers/Skew/Liveness.agda) — Bounded liveness for the skew stack.
- [ ] [Straight.Liveness.Bounds.Base](Towers/Straight/Liveness/Bounds/Base.agda)
- [ ] [Straight.Liveness.Bounds.Properties](Towers/Straight/Liveness/Bounds/Properties.agda)
- [x] [Straight.Liveness.Bounds](Towers/Straight/Liveness/Bounds.agda)
- [x] [Straight.Liveness](Towers/Straight/Liveness.agda)

## 4. Optional reading

### Appendix

- [ ] [Appendix.ObservationEmbedding](Towers/Appendix/ObservationEmbedding.agda) — When the inclusion of observation points embeds objects.
- [ ] [Appendix.Totality](Towers/Appendix/Totality.agda) — Reach a crossing point from any state, even an unreachable one.
- [ ] [Appendix.BoundedObservability](Towers/Appendix/BoundedObservability.agda) — Add the two machine costs of observing a straight composite.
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
- [ ] [Examples.HaltedSoundness](Towers/Examples/HaltedSoundness.agda)
- [ ] [Examples.BranchChoice](Towers/Examples/BranchChoice.agda)
- [ ] [Examples.ExactComposition](Towers/Examples/ExactComposition.agda)
- [ ] [Examples.IdentityLayer](Towers/Examples/IdentityLayer.agda)
- [ ] [Examples.SkewInterpretability](Towers/Examples/SkewInterpretability.agda)

- [ ] [Examples](Towers/Examples.agda) — Index by computational question.

`Towers/Everything.agda` is generated by the build. Skip it during review.
