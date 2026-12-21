# Adjunction experiments

When would an implementation need to recover the original concrete
transition after translating it to the abstract computation and back?
We have proofs about this requirement, but no compelling use case yet.
These modules remain in `make check` and outside the core review.

One question to investigate is how these laws relate to bisimulation.
Here we fix both crossings before translating a transition. In a
bisimulation we typically start with related states and must find a
matching transition and related destination. Which hypotheses bridge
that gap? Which transitions, including slack, count as observable?

The general [roundtrip law](../../Skew/Excursion.agda) stays in the core.
[RoundtripRecovery](RoundtripRecovery.agda) asks for recovery in both
directions, allowing a prescribed advance.
[AlignedAdjunction](AlignedAdjunction.agda) derives the laws from
interpretability in both directions for a shared span.
[InterpretationViaObservation](InterpretationViaObservation.agda)
constructs one translation. [Functors](Functors.agda) relates exact
recovery to an ordinary adjunction.

If we return to [composition](AdjunctionComposition.agda), can agreement
after the prescribed advance replace unique factorization?

[Examples](Examples.agda) exercises the constructions.
[IdentityLayer](IdentityLayer.agda) and [TerminationSoundness](TerminationSoundness.agda)
extend two counterexamples from the main review.
[SpanAdjunction](SpanAdjunction.agda) considers adjunctions of the spans
themselves, a separate question.
