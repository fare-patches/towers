# Towers TODO

## Skew review order

A check records a completed discussion. Keep it when a file moves.
For later changes, list just the part to revisit beside the module
that uses it. Check off a follow-up once we have discussed it.

### Deferred experiments

[Adjunctions](Towers/Experiments/Adjunction/README.md) remain checked by Agda.
They are outside this review and the merge checklist.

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
