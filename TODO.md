# Towers TODO

## Review bookmark

We finished [Skew.Lag](Towers/Skew/Lag.agda). **Resume with
[Skew.Totality](Towers/Skew/Totality.agda)**, then
[Skew.Prefix](Towers/Skew/Prefix.agda). Start by asking what a layer can
supply after a simple transition and which effects it still has to explain.

- [ ] Continue through [Towers.Skew](Towers/Skew.agda), following imports
  as needed. Include the new soundness and effect interpretation proofs.
  Move this bookmark as we go.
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
  [comment conventions](NAMING.md#towers-conventions). Keep Cubical
  examples independent of Towers.
- [ ] **After merging `skew-implementation`**, email Roland Baumann.
  Link the merged work and ask how his lax maps for removing identity
  layers interact with our tests on admissible lags. See
  [his dissertation](https://rave.ohiolink.edu/etdc/view?acc_num=case1743530918038708),
  especially §2.5.

## Questions to revisit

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
