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

- [ ] Formalize how the simulations of CompCert relate to realizability
  and observability. See Leroy2009Backend and CompCert2026 in
  [towers.bib](towers.bib). [Simulation](Towers/Appendix/Simulation.agda)
  already compares whole runs. What's missing is Leroy's notion of a
  single step, his measure against stuttering, and the way he derives one
  direction from the other. Keep it in the Appendix. Work in this order,
  and stop when it no longer teaches us anything:
  1. Generate a computation from single steps, each emitting a
     list of events. Take as bridge runs all the pairs of runs with
     the same events between matching states. Prove that matching each
     source step yields `StrongRealizabilityForAllTransitions`.
  2. Require a well-founded measure to decrease whenever we match a
     source step with no target step. Prove that a productive source
     execution then forces progress in the target. This should be
     `Liveness` of the converse bridge.
  3. Do the same for each target step. We should obtain `Observability`
     without slack, and `Liveness` in the usual direction.
  4. Derive observability from realizability when the target has no choice.
     Suppose that of two target runs from the same state, one always
     extends the other. Realize source steps until the result
     extends the run we interrupted. What remains of it is our slack.
     When must such a realization exist? It takes a source program that
     hasn't halted, and the measure above. What if it has halted?
     Compare the resulting bridge with `withSlack` for the converse bridge.
  5. Let the target receive inputs. Two of its runs may then differ, but only
     in what they receive. Leroy requires that the source accept any input
     the target may receive. Is that enough for us? Exhibit a scheduler,
     whose choices emit no event, for which step 4 fails.
  6. CompCert only makes promises about source programs that cannot
     go wrong. Can we model undefined behavior without
     changing our definitions, or must our properties be restricted
     to some abstract states?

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
  Compare HerlihyWing1990 and Golab2011 in [towers.bib](towers.bib).

- [ ] Which laws hold when we insert or remove an identity layer?
  [Forgetting slack](Towers/Appendix/SlackIdentity.agda) can lose the
  interruption point. Check how the two ways of removing successive
  identity layers interact with regrouping.

- [ ] Can a forward compiler choose [residuals](Towers/Appendix/SlackSpan.agda)
  coherently when requests are split or combined? The proof in
  [Simulation](Towers/Appendix/Simulation.agda) handles one request
  at a time. It allows different choices for a composite request.

## Bibliography

- [ ] Locate a public copy of Rideau1999 and check the original definitions.
- [ ] Check the 1998 CNET report *Vers une Approche Formelle de la Réflexion*
  against the manuscript before describing its relation to Rideau1999
  in [towers.bib](towers.bib).
