# Towers TODO

## Skew review order

Start with the first unchecked file. Check it off when we finish discussing
it. Each module follows its skew dependencies, including the ones used by
the examples and counterexamples. The shared fixtures can be read in place.

1. [x] [Comma](Towers/Comma.agda)
2. [x] [Skew.Base](Towers/Skew/Base.agda)
3. [x] [Skew.Lag](Towers/Skew/Lag.agda)
4. [x] [Skew.Excursion](Towers/Skew/Excursion.agda)
5. [x] [Skew.Composition](Towers/Skew/Composition.agda)
6. [x] [Skew.Budget](Towers/Skew/Budget.agda)
7. [x] [Skew.Totality](Towers/Skew/Totality.agda)
8. [x] [Skew.Lagging.Span](Towers/Skew/Lagging/Span.agda)
9. [ ] [Skew.BoundedExcursions](Towers/Skew/BoundedExcursions.agda)
10. [ ] [Skew.Trip](Towers/Skew/Trip.agda)
11. [ ] [Skew.Soundness](Towers/Skew/Soundness.agda)
12. [ ] [Counterexamples.FullEmbeddings.Composition](Towers/Counterexamples/FullEmbeddings/Composition.agda)
13. [ ] [Counterexamples.FullEmbeddings.WithLag](Towers/Counterexamples/FullEmbeddings/WithLag.agda)
14. [ ] [Counterexamples.FullEmbeddings](Towers/Counterexamples/FullEmbeddings.agda)
15. [ ] [Skew.BoundedTrips](Towers/Skew/BoundedTrips.agda)
16. [ ] [Skew.SpotTrip](Towers/Skew/SpotTrip.agda)
17. [ ] [Skew.BoundedSpotTrips](Towers/Skew/BoundedSpotTrips.agda)
18. [ ] [Counterexamples.SkewSoundness](Towers/Counterexamples/SkewSoundness.agda)
19. [ ] [Counterexamples.ExactComposition](Towers/Counterexamples/ExactComposition.agda)
20. [ ] [Examples.Resumption](Towers/Examples/Resumption.agda)
21. [ ] [Skew.Residual](Towers/Skew/Residual.agda)
22. [ ] [Counterexamples.BranchChoice](Towers/Counterexamples/BranchChoice.agda)
23. [ ] [Skew.Lagging.Implementation](Towers/Skew/Lagging/Implementation.agda)
24. [ ] [Examples.Residual](Towers/Examples/Residual.agda)
25. [ ] [Counterexamples.SpanAdjunction](Towers/Counterexamples/SpanAdjunction.agda)
26. [ ] [Skew.Composition.Associativity](Towers/Skew/Composition/Associativity.agda)
27. [ ] [Skew.Composition.Unitors](Towers/Skew/Composition/Unitors.agda)
28. [x] [Skew.Excursion.Properties](Towers/Skew/Excursion/Properties.agda)
29. [ ] [Skew.RoundtripRecovery](Towers/Skew/RoundtripRecovery.agda)
30. [ ] [Skew.AlignedAdjunction](Towers/Skew/AlignedAdjunction.agda)
31. [ ] [Examples.DisjointSafePoints](Towers/Examples/DisjointSafePoints.agda)
32. [ ] [Counterexamples.TerminationSoundness](Towers/Counterexamples/TerminationSoundness.agda)
33. [ ] [Counterexamples.IdentityLayer](Towers/Counterexamples/IdentityLayer.agda)
34. [ ] [Skew.InterpretationViaObservation](Towers/Skew/InterpretationViaObservation.agda)
35. [ ] [Skew.Functors](Towers/Skew/Functors.agda)
36. [ ] [Skew.AdjunctionComposition](Towers/Skew/AdjunctionComposition.agda)
37. [ ] [Examples.Adjunction](Towers/Examples/Adjunction.agda)
38. [ ] [Skew](Towers/Skew.agda)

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
  [comment conventions](NAMING.md#principles). Keep Cubical
  examples independent of Towers.
- [ ] **After merging `skew-implementation`**, email Roland Baumann.
  Link the merged work and ask how his lax maps for removing identity
  layers interact with our tests on admissible lags. See
  [his dissertation](https://rave.ohiolink.edu/etdc/view?acc_num=case1743530918038708),
  especially §2.5.

## Questions to revisit

- [ ] When does the unique interpretation supplied by skew soundness respect
  earlier observations? Relate moving either switch to the laws of
  [Excursion](Towers/Skew/Excursion.agda), independently of liveness.

- [ ] Which coherence laws hold for comma composition with one-way units?
- [ ] Can agreement after the prescribed advance replace unique
  factorization in [adjunction composition](Towers/Skew/AdjunctionComposition.agda)?
- [ ] For a forward compiler, when can we choose
  [residuals](Towers/Skew/Residual.agda) coherently for every abstract
  transition?

## Bibliography

- [ ] Locate a public copy of Rideau1999 and check the original definitions.
- [ ] Check the 1998 CNET report *Vers une Approche Formelle de la Réflexion*
  against the manuscript before describing its relation to Rideau1999
  in [towers.bib](towers.bib).
