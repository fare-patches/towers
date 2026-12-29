# Towers TODO

NB: Largely clanker-maintained, with some occasional human cleanup.

## Cubical

- [ ] **Weekly while open**, check [agda/cubical#1351](https://github.com/agda/cubical/pull/1351)
  for feedback, failing checks and conflicts. Last checked 2026-12-28.
  The PR was open with no comments or reviews. GitHub reported
  `action_required` for the [Ubuntu build](https://github.com/agda/cubical/actions/runs/50399215310).
  Next check 2027-01-04.

- [ ] Incorporate feedback before proposing the next piece of the
  [spans series](https://github.com/fare-patches/cubical/tree/spans).
  Keep reviews small and link the roadmap and downstream uses.

## During the review

- [ ] Work out the disconnected islands example in Skew.Base. A JIT
  can take over from an interpreter after a stretch of code it cannot
  execute. Exhibit realization point reachability without realizability.
  Distinguish initializing a fresh machine from resuming a particular
  suspended machine whose past we must respect.

## After the mathematical review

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

- [ ] Which laws hold when we insert or remove an identity layer?
  [Forgetting slack](Towers/Appendix/SlackIdentity.agda) can lose the
  interruption point. Check how the two ways of removing successive
  identity layers interact with regrouping.

## Paper

- [ ] Answer Reviewer #2's question up front. What can a debugger or JIT
  do through two independently verified layers that existing simulation
  proofs don't already guarantee?

- [ ] Open with [Parity](Towers/Examples/Liveness.agda). Both layers
  are live, yet their safe points never coincide again after zero.
  Exact composition loses liveness. Skew composition retains a two-tick
  bound. Explain why accounting for progress and reaching a point where
  the debugger can report it are separate obligations.

- [ ] Show who chooses. Use the same [fork](Towers/Examples/BranchChoice.agda)
  twice. A compiler may settle an internal choice, but must honor either
  branch if the caller chooses. Compare both directions of simulation
  with alternating simulation and interface automata. Can we accept
  every admissible input from every role and still finish observing
  without consuming another input?

- [ ] Show what counts as progress. [Spinning](Towers/Examples/Residual.agda)
  admits simulations both ways while the machine can spin forever.
  Compare with [CompCert's decreasing ranks](Towers/Appendix/CompCert.agda)
  and liveness-preserving simulations. State exactly which guarantees
  each recovers.

- [ ] Explain why the [common future](Towers/Skew/Composition.agda)
  earns its keep. Derive it from the need to reconcile two accounts
  of the intermediate computation when neither is ahead. Show how the
  slack recorded at one crossing constrains the next. Compare with
  vertical composition in CompCertO. Prove a separation under explicit
  hypotheses or show how to recover the same guarantees there.

- [ ] Prove an operational soundness theorem for repeated interruption,
  observation and resumption through a stack. What must the caller
  remember? Who controls the continuation? State when the reports fit
  one abstract run, which effects are preserved and how much extra
  work the caller may have to wait for.

- [ ] Work through one realistic [deoptimization case](#comparisons-with-other-formalisms)
  from source to machine and back. Pick two passes with mismatched
  safe points and an externally visible effect. Show what the local
  proofs buy us when either pass is replaced. Identify any additional
  proof needed for the stack as a whole.

## Comparisons with other formalisms

- [ ] **Symmetric edit lenses.** Compare propagating edits in both
  directions with keeping a common bridge state between requests.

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

## Back-Computations (v3)

- [ ] The next logical step after implementations is back-computations,
  the third axis of reflection from "Creators, Turtles and Puppeteers".
  (Quite possibly, to do it right we will have to also implement the first axis.)
  A back-computation is a computation that controls another at runtime.
  What does that even mean, formally? How can we express that in a general way,
  without making it trivial and useless?
  Probably the categorical variant involves sketches (esquisses), diagrams, schemas, etc.,
  together with some notion of roles to determine who controls which side of the API,
  so that an API specification can be turned into complete structures.
  Each transition in a set that generates the rest has an owner.
  A role must accept every generator it doesn't own, and may restrict those it does.

- [ ] The ability to violate some of the implementation properties is a capability;
  for instance, violating liveness and halted soundness by allowing
  for back-time and front-time to diverge is possible but not a given.
  Scheduling with fairness is a back-computation issue.
  A policy can keep serving one client while indefinitely renewing
  another client’s slack, even if each advance stays within budget.
