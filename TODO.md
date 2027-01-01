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

## Graded categories and slack

- [ ] Try grading by [simplicity tests](Towers/Test.agda) on a single
  computation. Order tests by implication (`MiddleCompatible`), or keep
  the maps between witnesses as morphisms. Let `P ⊗ Q` accept a run
  that splits into a prefix passing `P` and a suffix passing `Q`.
  Show that a map from `P ⊗ Q` to `R` amounts to `ComposableTests P Q R`.
  Check associativity and the unit `noSlack`. Which families of
  admissible tests are closed under this product?

- [ ] Across layers the tests apply to different computations.
  [Skew composition](Towers/Skew/Composition.agda) stores the intermediate
  slack and evidence that it passes its test in the crossing point.
  Only the outer test remains explicit. Weakening an intermediate
  test can admit new crossing points. Which guarantees survive the
  new obligations at those points?

- [ ] For an implementation of A in C, try translating budgets by
  `O : Test A → Test C` for observation and `R : Test C → Test A` for
  realization. How much concrete slack suffices to accommodate a given
  abstract advance when observing? Include the cost of executing
  outstanding slack. Ask the dual question when realizing.
  Are these total functions? An advance may have no implementation
  within any admissible budget, or several incomparable budgets may
  suffice. Start with a relation between tests. When does it admit a
  least sufficient budget? Check monotonicity and whether composing
  translations gives a sound bound for the whole tower.

## Paper

Correctly implementing a computation and providing reflective access
to its execution are distinct problems. How can a debugger or JIT
observe and resume a running program through independently verified
layers that never synchronize?

- [ ] Open with [MissingLift.Alternating](Towers/Examples/Observability.agda).
  The computations are identical and the identity relation is a
  bisimulation. Yet we can only resume with the flag clear and observe
  with it set. Both operations work with slack. Neither set of crossing
  points alone supports simulation. Which of these facts could we
  deduce from the bisimulation alone?

- [ ] Acknowledge early how alternating simulation distinguishes who
  chooses a move, how decreasing ranks rule out infinite stuttering
  and how open simulations compose across compiler passes. If a
  debugger requests an interruption now, how soon can it obtain
  a source state, and what can it do with that state?

- [ ] Break exact composition with [Parity](Towers/Examples/Liveness.agda).
  Both layers are live, yet their safe points never coincide again after zero.
  Exact composition loses liveness. Skew composition retains a two-tick
  bound. Explain why accounting for progress and reaching a point where
  the debugger can report it are separate obligations.

- [ ] Give forward simulation its strongest reading in
  [Parity](Towers/Examples/ForwardSimulation.agda). Derive the enlarged
  relation from the [universal property](Towers/Appendix/SkewUniversal.agda)
  by rounding up to the next even tick. The ranked simulations compose.
  In InterruptedReply, the proof can see a bit before choosing the
  silent step. The running machine can commit before the caller supplies
  it. No matching relation can then support both inputs and observation
  without further input. The target is nondeterministic. Check how
  CompCertO handles this example when we expose the input request.

- [ ] Show who chooses. Use the same [fork](Towers/Examples/BranchChoice.agda)
  twice. A compiler may settle an internal choice, but must honor either
  branch if the caller chooses. Can we accept every admissible input
  from every role and still finish observing without consuming another
  input?

- [ ] Show what counts as progress. [Spinning](Towers/Examples/Residual.agda)
  admits simulations both ways while the machine can spin forever.
  Which concrete steps count as work, and when must that work yield
  abstract progress?

- [ ] Explain why the [common future](Towers/Skew/Composition.agda)
  earns its keep. Derive it from the need to reconcile two accounts
  of the intermediate computation when neither is ahead. Show how the
  slack recorded at one crossing constrains the next.

- [ ] Take on Reviewer #2's objection in the body of the paper
  (Koenig2020, ch. 9, and Koenig2021). Why can't we add interrupt,
  observe and resume requests to the semantics and use CompCertO's
  open simulations? Distinguish resuming after an external call from
  handling an interruption requested between calls.

- [ ] Try that encoding on two passes with the same allowed requests,
  visible effects and slack budgets as the skew stack. Do the separate
  simulation proofs compose vertically to give the same runtime
  guarantees as the skew stack? If so, show how to derive those proofs
  from the local crossing procedures. If it fails, isolate the missing
  hypothesis or exhibit a counterexample. Can recording the common
  future repair the encoding?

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

### Related work

Use the [annotated bibliography](BIBLIOGRAPHY.md) to find the proofs.
For each comparison, fix what the caller can request and observe.
Prove a separation under explicit hypotheses or show how the existing
theory recovers the same guarantee.

- [ ] **Simulation and bisimulation** (Milner1971, Park1981).
  In [Endpoints](Towers/Examples/Endpoints.agda), two steps implement
  three and vice versa. Why does the same bridge fail the bisimulation
  game at the first internal step? What changes if we hide internal
  steps or enlarge the relation? Can we actually resume at a related pair?

- [ ] **Alternating simulation** (deAlfaro2001, *Interface Automata*).
  Compare weakening input assumptions and strengthening output guarantees
  with selecting the transitions a caller can demand in
  [Realizability](Towers/Straight/Realizability.agda). Who chooses the
  outcome when several transitions accept the same input?

- [ ] **Compiler correctness** (Leroy2009Backend, CompCert2026).
  Use the [CompCert step diagrams](Towers/Appendix/CompCert.agda) to
  explain what happens when we interrupt a sequence of target steps
  implementing one source step. Under what hypotheses can we finish
  the sequence within the debugger's slack budget?

- [ ] **Liveness** (Attie2011). Which infinite plays does a decreasing
  rank in CompCert rule out? Compare liveness-preserving simulations
  with [the bounds that compose](Towers/Skew/Liveness.agda) when the
  two layers never synchronize again.

- [ ] **Refinement mappings** (Abadi1991, Lynch1995). Use the
  [digit machine](Towers/Examples/Prophecy.agda) to distinguish
  predicting a result in a proof from waiting for it at runtime.
  Say who controls the wait and where our finite-run comparison ends.

- [ ] **On-stack replacement and deoptimization** (DElia2018,
  Flueckiger2018). In the case study, identify which state the
  compensation code must reconstruct and where execution can resume.
  Which obligations can each compiler pass discharge independently?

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

### Inputs, environments and roles

- [ ] For each user, include in the environment every role another
  user may play, even one they share. For the system, include all user
  roles. Require realization to support every admissible input from
  every role. Can we observe without further input from the environment?
  An output may be autonomous at one level and require an acknowledgement
  or waiting for the receiver to free a buffer at the next.

- [ ] Describe a role by the nondeterministic computation allowing all
  behaviors consistent with its protocol. Use implementation to express
  specialization. A player may resolve its own choices but must still
  accept the inputs the protocol leaves to others. Work out which
  forms of Interpretability and Realizability suffice.

- [ ] Distinguish individual from collective coherence. Two users sharing
  a role may each reply once when the protocol requires exactly one
  reply between them. When does their parallel composition still
  implement the role? For each obligation, say who requires it, who
  undertakes it and who may assume it. What can we prove, enforce at
  runtime through arbitration or checks, or help users uphold through
  the interface? State the remaining assumptions explicitly.
