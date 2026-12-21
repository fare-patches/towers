# Adjunction experiments

I asked GPT 6.3 Astra to think about what Adjunction means
for aligned and skew Implementations, and that's what it came up with.
There's a lot of redundant, trivial, overly strong or trivial slop in there,
but maybe there's also something interesting that is hidden in the slop
that I can't see. So I'm leaving it here for now.
My guess is that some of it might be useful if refactored and explained
properly, to describe implementation layers that are
isomorphisms or bisimulations.
—Faré

GPT:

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
[AdjunctionUpToSimple](Base.agda) asks for recovery in both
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
