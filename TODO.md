# Towers TODO

## Cubical

- [ ] **Weekly while open**, check [agda/cubical#1351](https://github.com/agda/cubical/pull/1351)
  for feedback, failing checks and conflicts. Last checked 2026-12-19.
  The PR was open with no comments or reviews. GitHub reported
  `action_required` for the [Ubuntu build](https://github.com/agda/cubical/actions/runs/50399215310).
  Next check 2026-12-26.
- [ ] Incorporate feedback before proposing the next piece of the
  [spans series](https://github.com/fare-patches/cubical/tree/spans).
  Keep reviews small and link the roadmap and downstream uses.

## During the review

- [ ] Work out the disconnected islands example in Skew.Base. A JIT
  can take over from an interpreter after a stretch of code it cannot
  execute. Exhibit realization point reachability without realizability.
  Distinguish initializing a fresh machine from resuming a particular
  suspended machine whose past we must respect.

- [ ] Revisit the dancer in [Straight.Interpretability](Towers/Straight/Interpretability.agda).
  The caller may care which way she spins even if the machine draws
  the same silhouette either way. What can the bridge states retain?
  For weak interpretability, give an example where two abstract runs
  remain possible even with both bridge endpoints fixed.

## After the mathematical review

- [ ] After merging `skew-implementation` into master, update the thesis
  against the merged definitions and proofs. Revisit the progress
  preservation and dead-end freedom diagrams in particular.

- [ ] In the thesis, discuss what the metacomputation can do after
  observing a running machine. Observation and realization needn't
  appear as events in the computation being observed.
  In a straight implementation the caller can resume at the very same
  bridge state, treating the continuation as part of the same run or
  as a new run. What commitments must the caller remember across calls?
  In a skew implementation an observation point needn't be a realization
  point. The caller may realize afresh from the observed abstract state,
  allowing for further abstract slack, or observe non-destructively
  while the original machine continues. In the latter case, what makes
  the observation valid for the run that actually continues? Even silent
  slack on a copy can commit to a branch the machine never takes.
  Decide later which distinctions also merit comments in Towers.

- [ ] **After merging `skew-implementation`**, email Roland Baumann.
  Link the merged work and ask how his lax maps for removing identity
  layers interact with our tests on admissible slack. See
  [his dissertation](https://rave.ohiolink.edu/etdc/view?acc_num=case1743530918038708),
  especially §2.5.

## Questions to revisit

- [ ] [EarliestObservation](Towers/Appendix/EarliestObservation.agda)
  compares the chosen advance with every way to reach an observation
  point. What survives if we compare only advances that pass the test?
  What if we require only reachability of the other observation points
  without accounting for the effects of the runs that reach them?

- [ ] When can we stitch partial implementations of the same program
  into a complete one? Let an interpreter handle the gaps between
  compiled fragments. Which transitions must the components cover?
  Prove that switching preserves the effects already produced and
  neither duplicates nor loses them. When does the whole satisfy
  realizability even if the individual components do not?

- [ ] Can we bound the cost of crossing itself independently of the
  slack needed to reach a crossing point? For instance, the machine
  may already be stopped while copying its state is expensive.

- [ ] Given liveness and observability, when can a later observation
  certify the progress already experienced? Allow a separate budget
  for observation. What ensures that its account agrees with the
  earlier progress, even if the machine has since committed to a branch?

- [ ] Which reflective operations rely on the synchronous interface of
  a straight implementation? In particular, when can we observe and
  resume at the same bridge state without advancing either computation?
  Check what it takes to stop at the first event of interest when
  `StrongLiveness` supplies some progressing boundary.
  Prove what lets us alternate abstract and concrete execution, and
  identify any extra hypotheses.

- [ ] When can an observer stand by an earlier choice? Suppose two
  overlapping writes set a register to 1 and 2. Either order may explain
  the run so far. If we commit to writing 1 then 2, a subsequent read of 1
  with no intervening write refutes our choice. Formalize what it takes
  to extend a chosen bridge run as execution continues.
  [Interpretability](Towers/Skew/Interpretability.agda) fixes both endpoints
  of one interval. What guarantees a compatible next endpoint?
  Compare Herlihy and Wing (Herlihy1990) with Golab, Higham and Woelfel
  (Golab2011) in [towers.bib](towers.bib).

- [ ] Which laws hold when we insert or remove an identity layer?
  [Forgetting slack](Towers/Appendix/SlackIdentity.agda) can lose the
  interruption point. Check how the two ways of removing successive
  identity layers interact with regrouping.

- [x] [ResidualLenses](Towers/Appendix/ResidualLenses.agda) characterizes
  coherent residual choices by delta lenses on the span with stored
  slack when abstract states form a set. These choices compose when
  the lower policy handles the intermediate realization budget.

- [ ] **Defer to v3 or v4.** A back-computation is a computation that
  controls another at runtime, for instance by deciding which client
  to serve next. Consider fairness as a motivation for modeling it.
  A policy can keep serving one client while indefinitely renewing
  another client’s slack, even if each advance stays within budget.

## Comparisons with other formalisms

- [x] [Delta lenses](Towers/Appendix/DeltaLens.agda) preserve the chosen
  bridge run when batching requests. [The dial](Towers/Examples/DeltaLens.agda)
  shows why exact realization alone does not suffice. For advances
  already made, see [ResidualLenses](Towers/Appendix/ResidualLenses.agda).

- [ ] **Symmetric edit lenses.** Compare propagating edits in both
  directions with keeping a common bridge state between requests.

- [ ] **Linearizability and strong linearizability.** Use the overlapping
  writes above to separate choosing a legal sequential history for each
  prefix from making choices that stand up to every later read. With
  histories ordered by extension, when is a strong linearization function
  exactly a functorial section of the concrete leg?

- [ ] **Refinement mappings.** Compare the bridge with the history and
  prophecy variables of Abadi and Lamport (Abadi1991).
  When does remembering the past suffice?
  Can waiting to observe replace prophecy? Separate a bounded wait, a
  finite wait with no uniform bound, and dependence on an infinite future.

- [ ] **On-stack replacement and deoptimization.** Compare the compensation
  code of D'Elia and Demetrescu (DElia2018) with observing one
  implementation and realizing the result in another.
  Prove when migration preserves the effects already produced without
  repeating any of them. How do the costs of several migrations compose?

## Bibliography

- [ ] Locate a public copy of Rideau1999 and check the original definitions.
- [ ] Check the 1998 CNET report *Vers une Approche Formelle de la Réflexion*
  against the manuscript before describing its relation to Rideau1999
  in [towers.bib](towers.bib).
