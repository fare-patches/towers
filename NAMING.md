# Naming of implementation properties

Name each new property here first. Use its English name in the thesis and
`Is` followed by the name in CamelCase for its Agda predicate. Reserve
“strong” for a variant that implies the ordinary property. Prefer the
relational vocabulary to adding “co-” to a property of the interpretation.

## Conventions

The prefix `Is` names a condition and does not imply proof irrelevance.
Use a verb when the predicate reads as a clause, as in `AdmitsCuts`.
Use a noun for the data we manipulate. For example, an
`ObservationWitness c` consists of a representative x in O and a path
j(x) ≡ c. There can be several such witnesses. For a sound implementation,
`observationUnique` proves that any two witnesses for c are equal.

A computation is a category. Its objects are **states** and its morphisms
are **transitions**. A **step** is a designated atomic transition when
such a designation is given. Transitions need not have a decomposition
into steps, and different decompositions can agree.

An implementation goes down from abstract A to concrete C. Its span is
$A \xleftarrow{\phi} O \xrightarrow{j} C$. Both legs are functors.
The interpretation φ goes up. The concrete leg j presents the observable
part of C in a sound implementation. Arbitrary spans can be unsound.
Composition is written `U I⋆ L`, upper layer first. In the resulting category,
computations are objects and implementations up to invertible comparison
are morphisms. The comparison determines which choices are significant.
An implementation is partial if some abstract state has no implementation.

In composition proofs, `Upper`, `Lower` and `Composite` name the property
modules for `U`, `L` and `U I⋆ L`. Use `VU`, `VL` and `VC` for their
respective `View` modules. For example, `VL.Φ` interprets the lower
layer and `Lower.IsLive` states a property of that layer.

## Structural properties

Relational names read downwards. Unqualified functor names refer to j.
“Locally” fixes two objects of O before considering transitions. Thus totality
and local totality concern the left leg. Earlier drafts called local
totality “fullness”, and the code later called it “cofullness”.

| English | Agda | Condition |
|---|---|---|
| total | `IsTotal` | φ is surjective on states |
| surjective | `IsSurjective` | j is surjective on states |
| functional | `IsFunctional` | equal abstract states give equal concrete states |
| injective | `IsInjective` | equal concrete states give equal abstract states |
| locally total | `IsLocallyTotal` | φ is full |
| full | `IsFull` | j is full |
| locally functional | `IsLocallyFunctional` | equal abstract transitions give equal concrete transitions |
| locally injective | `IsLocallyInjective` | equal concrete transitions give equal abstract transitions |
| faithful | `IsFaithful` | j is faithful |
| fully faithful | `IsFullyFaithful` | j induces equivalences on hom-sets |
| sound | `IsSound` | j embeds states and is fully faithful |

Injectivity allows several witnesses over the same concrete state if
they agree on its abstract meaning. Soundness requires the fibers of j
to be propositions, without assuming that state spaces are sets.

Structural existence tests use pointwise propositional truncation.
`SplitTotal`, `SplitLocallyTotal`, `SplitSurjective` and `SplitFull` supply
actual choices. The corresponding comparison laws preserve the chosen
data when specified. For dynamic properties the proof fields below are
constructive operations. No truncation or choice axiom is implicit.

## Dynamics

A `Progress` structure specifies `isProgress`, excludes identities and
is closed under composition on either side by arbitrary transitions.
`isStuttering` is its negation. Decidability is a separate hypothesis.
A change of state need not count as progress. Each property supplies its own
simplicity tests. For an implementation `I` from `A` to `C`,
`IsComplete I isSimpleA isSimpleC` uses `isSimpleA : Test A` for requests
and `isSimpleC : Test C` for realizations. In `IsObservable I isSimple`,
only the recovery suffix must satisfy `isSimple`. The same implementation
can satisfy one recovery budget and fail another.

| English | Agda | Meaning |
|---|---|---|
| complete | `IsComplete` | From the current representative, lift every simple abstract transition to a simple concrete one. |
| complete for all transitions | `IsCompleteForAllTransitions` | Lift every abstract transition, with arbitrary concrete cost. |
| convertible | `IsConvertible` | Move between any specified representations of the same state with identity abstract effect. |
| observable from x | `IsObservableFrom` | The observability condition holds for executions starting at the specified representative x. |
| observable | `IsObservable` | Every concrete prefix from j(x) admits a simple suffix making the composite the image under j of a transition from x in O. |
| observable and complete | `IsObservableAndComplete` | Both conditions hold for the simplicity tests fixed on the two systems. |
| boundedly observable | `IsBoundedlyObservable` | Recovery has a uniform cost bound. |
| strongly observable | `IsStronglyObservable` | Recovery exists and simple observable futures agree up to the supplied relation. |
| live | `IsLive` | A productive tree closed under taking prefixes contains observable abstract progress. |
| admits cuts | `AdmitsCuts` | Every factorization of an observed transition’s meaning has its first factor realized by an observable prefix of that same transition. |
| boundedly live | `IsBoundedlyLive` | A sufficiently long transition factors through an observable prefix making abstract progress. |
| strongly live | `IsStronglyLive` | Require a hit at an actual position of a productive tree, even without prefix closure. |
| step-complete | `IsStepComplete` | Each specified abstract step has a concrete realization of arbitrary length. |
| progress-preserving for given tests | `IsProgressPreservingFor` | If the abstract test can be met, some observed transition meets both tests. |
| progress-preserving | `IsProgressPreserving` | Abstract enabledness guarantees an observable transition making progress on both sides. |
| dead-end-free | `IsDeadEndFree` | When abstract progress is enabled, every concrete prefix extends to observable progress on both sides. |
| termination-sound | `IsTerminationSound` | Every reachable concrete state with no progress is observable and has a terminal meaning. |

Total and locally total together are equivalent as obligations to total,
complete for all transitions and convertible. This is mutual implication.
It does not identify different algorithms for choosing lifts. Completeness
for all transitions need not preserve simplicity. This is why we retire
“strong completeness”. See `Lifting.decomposition` for chosen witnesses
and `Lifting.Mere.mere-decomposition` for pointwise mere existence.

## Distinctions and open names

* Lock-step would require atomicity on both sides. `IsStepComplete` does
  not impose that condition.
* Dead-end freedom permits a run that always declines an available escape.
  It does not imply liveness.
* Termination soundness requires observability of the terminal state
  itself. It allows a concrete system to run forever. Neither termination
  soundness nor dead-end freedom implies the other in general. See
  [the counterexamples](Towers/Counterexamples/Terminal.agda) and
  [sufficient hypotheses](Towers/Progress.agda).
* “Relevant” is reserved for a future measure of contribution to progress.
  Its definition must address identity transitions and the choice of
  observable effects. Earlier “relevance” is now dead-end freedom.
* A refinement mapping on all reachable states is a separate proposed
  strengthening of observability. It needs an extension and coherence
  theorem before it can be identified with agreement of simple futures.

## Earlier terminology

| Earlier drafts or code | Current term |
|---|---|
| fullness of the implementation, cofullness | local totality |
| strong completeness | totality and local totality, with convertibility studied separately |
| weak completeness | retired because overshoot can lose observability under composition |
| advancing, non-advancing | progress, stuttering |
| safe transition | simple transition |
| advance preservation | progress preservation |
| determined | locally injective |
| co-liveness | termination soundness |
| relevance | dead-end freedom |
| immediate progress | bounded liveness with progress as both tests |

## Established names considered

These are comparisons for readers of the thesis. An equivalence with a
particular formalism requires specifying its transitions and observations.

| Term | Related terminology | Distinction here |
|---|---|---|
| implementation | refinement, data refinement | Implementations are first-class objects. |
| interpretation | abstraction function, retrieve function, refinement mapping, α | The functor carries effects and its domain can be restricted. |
| sound | partial correctness, safety | Soundness constrains concrete transitions between observable endpoints and their witnesses. |
| complete | simulation, open map, back condition | A request starts at a fixed representative and carries a simplicity constraint. |
| sound and complete | functional bisimulation, bounded morphism | Comparing the simple transitions in both directions also needs the interpretation to preserve simplicity. |
| observable | AG EF, home space, reachability | Recovery is relative to a specified implementation and budget. |
| strongly observable | refinement mapping, commit point | Compare the possible meanings after simple recovery. |
| live | divergence freedom, well-founded stuttering | The choice of progress predicates matters. |
| admits cuts | `AdmitsCuts` | Every factorization of an observed transition’s meaning has its first factor realized by an observable prefix of that same transition. |
| boundedly live | bounded response | A bound adds a finite test for violations. |
| progress-preserving for given tests | `IsProgressPreservingFor` | If the abstract test can be met, some observed transition meets both tests. |
| progress-preserving | relative deadlock freedom in Event-B | An available abstract move need not be the one realized. |
| progress, stuttering | visible and internal actions, TLA stuttering | The designation applies to arbitrary transitions, including composites. |
| dead-end-free | dead ends in planning, failures refinement | An escape must exist after each prefix. A run may still ignore it. |
| lock-step | lock-step simulation in CompCert | Reserve this for a step-to-step condition. |

One way to compare with abstract interpretation is to restrict to sets of
successors. Mapping concrete successors to abstract successors gives one
inclusion when the interpretation preserves the chosen transition test.
Lifting each requested successor gives the other inclusion. Equality of
these sets forgets which effects and witnesses realized a successor.

## Accepted clashes and distant homonyms

* `IsSound` requires j to embed states and be fully faithful, while
  `IsTerminationSound` requires every reachable terminal concrete state
  to be observable with a terminal abstract meaning.
* Type soundness often includes progress. Here progress preservation and
  termination soundness are separate. “Progress and preservation” in typing and
  progress conditions on concurrent algorithms also have different meanings.
* Totality concerns coverage of abstract states. Total correctness includes
  termination. In a partial-map interpretation of a span, check which leg
  is the inclusion before using the word “total”.
* Completeness concerns lifting. Completeness of lattices or categories
  concerns joins or limits.
* Observability concerns recovery. Other uses include reconstructing a
  state from outputs in control theory, contextual equivalence, reactive
  streams and physical observables. Unknown inputs in control theory also
  give a different meaning to “strong observability”.
* Liveness here concerns runs. Compiler liveness concerns future reads.
* Convertibility concerns migration between representatives. Lambda
  calculus uses the word for equality generated by reduction.
* Functional and injective are independent for relations. Injectivity
  means functionality of the converse.
* Relevance here concerns contribution to work. Relevance logic concerns
  use of premises.
