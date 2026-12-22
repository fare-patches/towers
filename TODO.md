# Towers TODO

Track the mathematical review in the [review checklist](review-checklist.md).
Agda checks the [independent journeys](Towers/Experiments/Independent/)
and [adjunctions](Towers/Experiments/Adjunction/README.md) too, but they
can wait until after the core review.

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

- [ ] When can an observer stand by an earlier choice? Suppose two
  overlapping writes set a register to 1 and 2. Either order may explain
  the run so far. If we commit to writing 1 then 2, a subsequent read of 1
  with no intervening write refutes our choice. Formalize what it takes
  to extend a chosen bridge run as execution continues.
  [Interpretability](Towers/Skew/Interpretability.agda) fixes both endpoints
  of one interval. What guarantees a compatible next endpoint?
  Compare HerlihyWing1990 and Golab2011 in [towers.bib](towers.bib).

- [ ] Prove associativity of [skew composition](Towers/Skew/Composition.agda).
  When we regroup three layers, can we recover the same bridge runs,
  observation points and realization points, including both advances?
  The [existing proof](Towers/Experiments/Independent/Associativity.agda)
  treats the two journeys independently.

- [ ] Which laws hold when we insert or remove an identity layer?
  [Forgetting slack](Towers/Skew/Slack/Properties.agda) can lose the
  interruption point. Check how the two ways of removing successive
  identity layers interact with regrouping.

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
