# Towers TODO

Track the mathematical review in the [review checklist](review-checklist.md).
Agda checks the [independent journeys](Towers/Experiments/Independent/)
too, but they can wait until after the core review.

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

- [ ] Expose `ObservationPointReachability` and `RealizationPointReachability`
  in [Skew.Base](Towers/Skew/Base.agda) using [Return](Towers/Return.agda).
  Finish the Realizability comment. Reaching a point gives us a state
  where we can switch levels. A roundtrip also accounts for the run
  from the previous crossing. Show how totality and returnability each
  imply the corresponding reachability property.

- [ ] Work out the disconnected islands example in Skew.Base. A JIT
  can take over from an interpreter after a stretch of code it cannot
  execute. Exhibit realization point reachability without realizability.
  Distinguish initializing a fresh machine from resuming a particular
  suspended machine whose past we must respect.

- [ ] Revisit the dancer in [Interpretability.Base](Towers/Interpretability/Base.agda).
  The caller may care which way she spins even if the machine draws
  the same silhouette either way. What can the bridge states retain?
  For weak interpretability, give an example where two abstract runs
  remain possible even with both bridge endpoints fixed.

- [ ] Revisit `DeadEndFreedom` in [Progress.Properties](Towers/Progress/Properties.agda).
  With Observability and NoPrematureHalting, it is equivalent to
  ProgressRealizability. Which formulation do we use? Check the spinning
  machine in [HaltedSoundness](Towers/Counterexamples/HaltedSoundness.agda)
  against both RunningSoundness and HaltedSoundness. Can we drop
  `haltedSoundness→deadEndFree` and its detour through decidability?

- [ ] When we introduce `Straight/`, move the laws requiring observation
  exactly where the machine halted there, including `HaltedIsSafe`
  (`HaltedObservable`), `SafeBeforeStuttering` and their uses. For skew
  implementations, prove that Observability and RunningPreservation
  at observation points suffice to report an abstract halt after
  admissible slack. A halted machine can still stutter.

## After the mathematical review

- [ ] After merging `skew-implementation` into master, update the thesis
  against the merged definitions and proofs. Revisit the progress
  preservation and dead-end freedom diagrams in particular.

- [ ] **After merging `skew-implementation`**, email Roland Baumann.
  Link the merged work and ask how his lax maps for removing identity
  layers interact with our tests on admissible slack. See
  [his dissertation](https://rave.ohiolink.edu/etdc/view?acc_num=case1743530918038708),
  especially §2.5.

## Questions to revisit

- [ ] Define a least observable point in [Skew.Slack](Towers/Skew/Slack.agda).
  Given a machine state, can we observe at a point from which every
  other admissible observation point is reachable? Compare this with
  requiring the chosen advance `f` to be a prefix of every admissible
  advance `g`, so that `f ⋆ h ≡ g` for some `h`. The distinction matters
  when two routes to the same state have different effects. Should
  leastness select among observations that already pass a simplicity
  test, or serve as the test itself?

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
  identify any extra hypotheses. If these operations justify a separate
  `Straight` API, keep `StraightImplementation` definitionally equal to
  `Implementation` and move [Composition](Towers/Composition.agda) to
  `Towers/Straight/Composition.agda`.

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
  [Forgetting slack](Towers/Experiments/SlackIdentity.agda) can lose the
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
