# Towers TODO

## Skew review order

A check records a completed discussion. Keep it when a file moves.
For later changes, list just the part to revisit beside the module
that uses it. Check off a follow-up once we have discussed it.

### Changes to review with Skew.Base and Skew.Interpretability

- [ ] [Base](Towers/Skew/Base.agda) marks one history. [Crossings](Towers/Skew/Crossings.agda)
  restricts its span and uses the ordinary [trip correspondence](Towers/Trips.agda).
  [Roundtrip](Towers/Skew/Coherence/Roundtrip.agda) shows when a crossing can move across an interval.
- [ ] [Stitching](Towers/Skew/Coherence/Stitching.agda) proves the four
  middle equations survive all eight ways of joining intervals.
  [Composition](Towers/Skew/Coherence/Composition.agda) stacks the layers.
- [ ] [Correspondence](Towers/Skew/Coherence/Correspondence.agda) recovers
  the old answers with their evidence. [Interpretation](Towers/Skew/Coherence/Interpretation.agda)
  derives the excursion laws and transports interpretability through stacking.

- [ ] Check [aligned](Towers/Skew/Crossings.agda) and the
  [aligned comparisons](Towers/Skew/Interpretability.agda). The more general
  [pair](Towers/Skew/Pair.agda) and [correspondence](Towers/Skew/Interpretability/ForPair.agda)
  lemmas still apply to independently chosen crossings and translations.

### Changes to revisit

- [x] With **UniqueSlack**, revisit only the identity slack proof in
  [Strong](Towers/Skew/Interpretability/Strong.agda) and the new hypotheses of
  [strongInterpretabilityCompose](Towers/Skew/Interpretability/StrongComposition.agda).

- [x] With **Interpretability**, check the orientation once in
  [View](Towers/Implementation.agda) and [Crossings](Towers/Implementation.agda).
  Revisit the shared [reachability lemmas](Towers/Trips.agda) alongside
  [Omission](Towers/Counterexamples/Omission.agda). Compare [aligned](Towers/Observation/Base.agda) and
  [skew](Towers/Skew/Trips.agda) returnability. Both take Home first.
- [x] With **BoundedTrips**, follow both slack transitions through
  [excursionCompose](Towers/Skew/Composition.agda) and
  [WithSlack](Towers/Skew/Budget.agda). The same proof handles both directions.
  Check the two specializations of [excursionEquiv](Towers/Skew/Excursion/Properties.agda).
- [x] With **Interpretability**, revisit [aligned interpretability](Towers/Interpretability/Base.agda). Which bits can we forget on states and transitions? Check the
  [composition proofs](Towers/Interpretability/Properties.agda) and
  [unused bit on a state](Towers/Examples/ObservationWitnesses.agda) alongside
  the [unused bit on a lift](Towers/Counterexamples/Confusion.agda).
- [x] With **SpotTrip**, revisit [identitySlack](Towers/Skew/Slack.agda#L30).
  Returning to the same state can still emit an event.
- [x] With **Slack.Properties**, revisit
  [withOutputSlack](Towers/Skew/Slack/Span.agda#L59). The original witness
  supplies the starting state of the output slack.

### Core modules

Start with the first unchecked module. Dependencies come first.

1. [x] [Skew.Base](Towers/Skew/Base.agda)
2. [x] [Skew.Excursion](Towers/Skew/Excursion.agda)
3. [x] [Skew.Slack](Towers/Skew/Slack.agda)
4. [x] [Comma](Towers/Comma.agda)
5. [x] [Skew.Excursion.Properties](Towers/Skew/Excursion/Properties.agda)
6. [x] [Skew.Composition](Towers/Skew/Composition.agda)
7. [x] [Skew.Budget](Towers/Skew/Budget.agda)
8. [x] [Trips](Towers/Trips.agda)
9. [x] [Skew.Trips](Towers/Skew/Trips.agda)
10. [x] [Skew.Interpretability](Towers/Skew/Interpretability.agda)
11. [x] [Skew.Interpretability.Aligned](Towers/Skew/Interpretability/Aligned.agda)
12. [x] [Skew.Interpretability.Composition](Towers/Skew/Interpretability/Composition.agda)
13. [x] [Skew.Totality](Towers/Skew/Totality.agda)
14. [x] [Skew.Slack.Span](Towers/Skew/Slack/Span.agda)
15. [x] [Skew.Slack.Properties](Towers/Skew/Slack/Properties.agda)
16. [x] [Skew.Interpretability.UniqueSlack](Towers/Skew/Interpretability/UniqueSlack.agda)
17. [x] [Skew.Interpretability.Strong](Towers/Skew/Interpretability/Strong.agda)
18. [x] [Skew.Interpretability.StrongComposition](Towers/Skew/Interpretability/StrongComposition.agda)
19. [x] [Skew.Interpretability.WithSlack](Towers/Skew/Interpretability/WithSlack.agda)
20. [x] [Skew.SpotTrip](Towers/Skew/SpotTrip.agda)
21. [x] [Skew.BoundedExcursions](Towers/Skew/BoundedExcursions.agda)
22. [x] [Skew.BoundedTrips](Towers/Skew/BoundedTrips.agda)
23. [x] [Skew.BoundedSpotTrips](Towers/Skew/BoundedSpotTrips.agda)
24. [x] [Skew.Slack.Implementation](Towers/Skew/Slack/Implementation.agda)
25. [x] [Skew.Associativity](Towers/Skew/Associativity.agda)
26. [ ] [Skew](Towers/Skew.agda)

### Examples and counterexamples

Read these alongside the claims they test or after the core modules.
Read shared fixtures where they are used.

1. [ ] [Examples.ObservationPolicies](Towers/Examples/ObservationPolicies.agda)
2. [ ] [Counterexamples.SkewInterpretability](Towers/Counterexamples/SkewInterpretability.agda)
3. [ ] [Counterexamples.ExactComposition](Towers/Counterexamples/ExactComposition.agda)
4. [ ] [Examples.Resumption](Towers/Examples/Resumption.agda)
5. [ ] [Examples.Residual](Towers/Examples/Residual.agda)
6. [ ] [Counterexamples.BranchChoice](Towers/Counterexamples/BranchChoice.agda)
7. [ ] [Examples.DisjointSafePoints](Towers/Examples/DisjointSafePoints.agda)
8. [ ] [Counterexamples.TerminationSoundness](Towers/Counterexamples/TerminationSoundness.agda)
9. [ ] [Counterexamples.IdentityLayer](Towers/Counterexamples/IdentityLayer.agda)

### Deferred experiments

[Adjunctions](Towers/Experiments/Adjunction/README.md) remain checked by Agda.
They are outside this review and the merge checklist.

### Before merging

- [ ] Before merging [the skew work](https://github.com/fare/towers/issues/2),
  run `make check` and review the examples and counterexamples alongside
  the claims they support.

## Cubical

- [ ] **Weekly while open**, check [agda/cubical#1351](https://github.com/agda/cubical/pull/1351)
  for feedback, failing checks and conflicts. Last checked 2026-12-19.
  The PR was open with no comments or reviews. GitHub reported
  `action_required` for the [Ubuntu build](https://github.com/agda/cubical/actions/runs/50399215310).
  Next check 2026-12-26.
- [ ] Incorporate feedback before proposing the next piece of the
  [spans series](https://github.com/fare-patches/cubical/tree/spans).
  Keep reviews small and link the roadmap and downstream uses.

## After the mathematical review

- [ ] **Documentation for wetware.** Revisit Towers and our Cubical
  contributions with a reader who missed the design discussions in mind.
  Explain the problem, give an example, then explain what each witness
  records and where each hypothesis matters. Follow the
  [comment conventions](WRITING.md). Keep Cubical
  examples independent of Towers.
- [ ] **After merging `skew-implementation`**, email Roland Baumann.
  Link the merged work and ask how his lax maps for removing identity
  layers interact with our tests on admissible slack. See
  [his dissertation](https://rave.ohiolink.edu/etdc/view?acc_num=case1743530918038708),
  especially §2.5.

## Questions to revisit

- [ ] Formalize a persistent observer's choices. Compare an actual
  [Answer](Towers/Trips.agda) for each interval with a choice that
  preserves earlier commitments. What lets a chosen history continue
  from an observation, including a possible return to a realization?
  See [the register example](README.md#choosing-and-remembering-an-explanation) and
  HerlihyWing1990 and Golab2011 in [towers.bib](towers.bib).

- [x] [Unique slack](Towers/Skew/Interpretability/UniqueSlack.agda) suffices to recover
  endpoint witnesses across layers. Compare [the flag](Towers/Counterexamples/SkewInterpretability.agda)
  and [three observation policies](Towers/Examples/ObservationPolicies.agda)
  with [retaining the slack](Towers/Skew/Interpretability/WithSlack.agda).
- [ ] When does the unique interpretation supplied by skew interpretability respect
  earlier observations? Relate moving either switch to the laws of
  [Excursion](Towers/Skew/Excursion.agda), independently of liveness.

- [ ] Which coherence laws hold for comma composition with one-way units?
- [ ] Investigate confluence for short advances only if a protocol needs to
  honor requests from a state already passed. Given a short advance `p`
  and a request `f` from the same state, when can we find remaining work
  `g` and a short overshoot `q` such that `p ⋆ g ≡ f ⋆ q`, including
  observable side effects? Can a forward compiler choose these
  [residuals](Towers/Examples/Fixtures/Residual.agda) coherently?

## Bibliography

- [ ] Locate a public copy of Rideau1999 and check the original definitions.
- [ ] Check the 1998 CNET report *Vers une Approche Formelle de la Réflexion*
  against the manuscript before describing its relation to Rideau1999
  in [towers.bib](towers.bib).
