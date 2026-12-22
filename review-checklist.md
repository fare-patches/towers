# Towers review checklist

Read the first unchecked file in sections 1 and 2. Every local Agda
import comes earlier in the list. Section 3 can wait.

- Check a file once we have discussed it in this pass. A successful typecheck alone leaves it open.
- A plain link marks a file that only re-exports other modules. Review its exports with the preceding group.
- When we merge, move or demote a file, update the list and keep the review decision with the surviving code.

The [earlier skew review](TODO.md#skew-review-order) records the previous pass.
We are revisiting it after the switch to a shared bridge.

## 1. Simple (direct) implementations

### The bridge and its two views

- [x] [Journey](Towers/Journey.agda)
- [x] [Implementation](Towers/Implementation.agda)
- [ ] [Structural](Towers/Structural.agda) — The header still uses `O` for the bridge. Check the notation against `A ← B → C`.

### Interpreting concrete runs

- [ ] [Interpretability.Base](Towers/Interpretability/Base.agda)
- [ ] [Category.Induced](Towers/Category/Induced.agda) — Shared by interpretation and skew crossings. Consider moving it to the category library.
- [ ] [Interpretation](Towers/Interpretation.agda)
- [ ] [Interpretability.Properties](Towers/Interpretability/Properties.agda)
- [Interpretability](Towers/Interpretability.agda)

### Observing and realizing states and transitions

- [ ] [Test](Towers/Test.agda)
- [ ] [Trips](Towers/Trips.agda)
- [ ] [Observation.Base](Towers/Observation/Base.agda)
- [ ] [Realizability.Base](Towers/Realizability/Base.agda)
- [ ] [Lifting](Towers/Lifting.agda)
- [ ] [Realizability.Properties](Towers/Realizability/Properties.agda)
- [Realizability](Towers/Realizability.agda)
- [ ] [Paths](Towers/Paths.agda)
- [ ] [Observation.Properties](Towers/Observation/Properties.agda)
- [ ] [Observation.Composition](Towers/Observation/Composition.agda)
- [Observation](Towers/Observation.agda)

### Progress, traces and liveness

- [ ] [Progress.Base](Towers/Progress/Base.agda)
- [ ] [Progress.Measure](Towers/Progress/Measure.agda)
- [ ] [Progress.Atomic](Towers/Progress/Atomic.agda)
- [ ] [Progress.Properties](Towers/Progress/Properties.agda)
- [Progress](Towers/Progress.agda)
- [ ] [Trace](Towers/Trace.agda)
- [ ] [Comma](Towers/Comma.agda) — Needed here by liveness and later by skew composition.
- [ ] [Liveness.Base](Towers/Liveness/Base.agda)
- [ ] [Liveness.Trace](Towers/Liveness/Trace.agda)
- [ ] [Liveness.Properties](Towers/Liveness/Properties.agda)
- [ ] [Liveness.Bounds.Base](Towers/Liveness/Bounds/Base.agda)
- [ ] [Liveness.Bounds.Properties](Towers/Liveness/Bounds/Properties.agda)
- [Liveness.Bounds](Towers/Liveness/Bounds.agda)
- [Liveness](Towers/Liveness.agda)

### Parallel composition and the category of implementations

- [ ] [Parallel.Base](Towers/Parallel/Base.agda)
- [ ] [Parallel.Properties](Towers/Parallel/Properties.agda)
- [Parallel](Towers/Parallel.agda)
- [ ] [Category](Towers/Category.agda)

## 2. Skew implementations

### Marking the bridge

- [ ] [Skew.Base](Towers/Skew/Base.agda)
- [ ] [Skew.Pair](Towers/Skew/Pair.agda) — Which results really need two independent spans?
- [ ] [Skew.Crossings](Towers/Skew/Crossings.agda)
- [ ] [Skew.Coherence.Roundtrip](Towers/Skew/Coherence/Roundtrip.agda) — Distinguish composing two bridge transitions from the extra roundtrip law in `Skew.Excursion`.

### Excursions, slack and trips

- [ ] [Skew.Excursion](Towers/Skew/Excursion.agda)
- [ ] [Skew.Excursion.Properties](Towers/Skew/Excursion/Properties.agda)
- [ ] [Skew.Slack](Towers/Skew/Slack.agda)
- [ ] [Skew.Composition](Towers/Skew/Composition.agda)
- [ ] [Skew.Budget](Towers/Skew/Budget.agda)
- [ ] [Skew.Trips](Towers/Skew/Trips.agda)
- [ ] [Skew.Totality](Towers/Skew/Totality.agda)
- [ ] [Skew.Slack.Span](Towers/Skew/Slack/Span.agda)
- [ ] [Skew.Slack.Properties](Towers/Skew/Slack/Properties.agda)

### Stacking histories

- [ ] [Skew.Coherence.Stitching](Towers/Skew/Coherence/Stitching.agda)
- [ ] [Skew.Coherence.Composition](Towers/Skew/Coherence/Composition.agda) — Which entries belong in the history, and which does the slack budget mark?
- [ ] [Skew.Coherence.Correspondence](Towers/Skew/Coherence/Correspondence.agda)

### Interpretability

- [ ] [Skew.Interpretability.ForPair](Towers/Skew/Interpretability/ForPair.agda)
- [ ] [Skew.Interpretability.Aligned](Towers/Skew/Interpretability/Aligned.agda)
- [ ] [Skew.Interpretability.Composition](Towers/Skew/Interpretability/Composition.agda)
- [ ] [Skew.Interpretability.UniqueSlack](Towers/Skew/Interpretability/UniqueSlack.agda)
- [ ] [Skew.Interpretability.Strong](Towers/Skew/Interpretability/Strong.agda)
- [ ] [Skew.Interpretability.StrongComposition](Towers/Skew/Interpretability/StrongComposition.agda)
- [ ] [Skew.Interpretability.WithSlack](Towers/Skew/Interpretability/WithSlack.agda)
- [ ] [Skew.Interpretability](Towers/Skew/Interpretability.agda) — Check which properties of the whole bridge transfer to marked endpoints.
- [ ] [Skew.Coherence.Interpretation](Towers/Skew/Coherence/Interpretation.agda)

### Bounds and regrouping

- [ ] [Skew.SpotTrip](Towers/Skew/SpotTrip.agda)
- [ ] [Skew.BoundedExcursions](Towers/Skew/BoundedExcursions.agda)
- [ ] [Skew.BoundedTrips](Towers/Skew/BoundedTrips.agda)
- [ ] [Skew.BoundedSpotTrips](Towers/Skew/BoundedSpotTrips.agda)
- [ ] [Skew.Slack.Implementation](Towers/Skew/Slack/Implementation.agda)
- [ ] [Skew.Associativity](Towers/Skew/Associativity.agda) — Check what the proof regroups, including whether it covers the whole marked history.

### Public interface

- [ ] [Skew](Towers/Skew.agda)

## 3. Optional reading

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
