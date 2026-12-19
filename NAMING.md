# Naming of implementation properties

Use Cubical's [naming conventions](https://github.com/agda/cubical/blob/master/NAMING.md).
Give properties English names that also work in the thesis. Reserve
“strong” for a variant that implies the ordinary property.

## Conventions

Put property types in `Base`, proofs in `Properties`, and re-export both
from the parent module. [Test](Towers/Test.agda) collects transition
tests, their compatibility conditions and `SimpleSystem`.

Keep reusable constructions in [Towers.Category](Towers/Category.agda).
Put named combinations in [Towers.Examples.Categories](Towers/Examples/Categories.agda).
Use
`<Property>Bicategory` and `<Property>Category`. Unprefixed names let
comparisons ignore the chosen evidence. The `Preserving` prefix requires
comparisons to preserve it.

Use lower camel case for terms and lemmas, including `idImpl` and
`totalCompose`. Use `is` for propositional properties such as `isTotal`.
Use upper camel case for types of data, including `SplitTotal` for
chosen representatives and `Completeness` for a lifting operation.
Even `Injectivity` and `Functionality` can carry data because paths
between states need not be propositions. A parameter such as
`isSimple` names a test whose result may also carry data.

An `ObservationWitness c` consists of a representative x in O and a path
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
respective `View` modules. For example, `VL.φ` interprets the lower
layer and `Liveness L` states a property of that layer.

## Structural properties

Relational names read downwards. Unqualified functor names refer to j.
“Locally” fixes two objects of O before considering transitions. Thus totality
and local totality concern the left leg. Earlier drafts called local
totality “fullness”, and the code later called it “cofullness”.

The first eight Cubical names come from `Cubical.Categories.Span.Relation`.
Faithfulness and full faithfulness are functor properties.

| English | Towers | Cubical | Condition |
|---|---|---|---|
| total | `isTotal` | `isLeftTotal` | φ is surjective on states |
| surjective | `isSurjective` | `isRightTotal` | j is surjective on states |
| functional | `Functionality` | `RightUnique` | equal abstract states give equal concrete states |
| injective | `Injectivity` | `LeftUnique` | equal concrete states give equal abstract states |
| locally total | `isLocallyTotal` | `isLocallyLeftTotal` | φ is full |
| full | `isFull` | `isLocallyRightTotal` | j is full |
| locally functional | `isLocallyFunctional` | `isLocallyRightUnique` | equal abstract transitions give equal concrete transitions |
| locally injective | `isLocallyInjective` | `isLocallyLeftUnique` | equal concrete transitions give equal abstract transitions |
| faithful | `isFaithful` | `isFaithful j` | j is faithful |
| fully faithful (anafunctorial soundness) | `isFullyFaithful` | `isFullyFaithful j` | j induces equivalences on hom-sets |
| sound | `isSound` | Defined in Towers | j embeds states and is fully faithful |

Injectivity allows several witnesses over the same concrete state if
they agree on its abstract meaning. Soundness requires the fibers of j
to be propositions, without assuming that state spaces are sets.

Structural existence tests use pointwise propositional truncation.
`SplitTotal`, `SplitLocallyTotal`, `SplitSurjective` and `SplitFull` supply
actual choices. The corresponding comparison laws preserve the chosen
data when specified. Dynamic properties carry witnesses by
default, so `Completeness`, `CompletenessForAllTransitions` and
`Convertibility` omit the `Split` prefix.
Their counterparts `isComplete`, `isCompleteForAllTransitions` and
`isConvertible` truncate the answer to each request separately.
No choice axiom is implicit.

## Dynamics

A `Progress` structure specifies `isProgress`, excludes identities and
is closed under composition on either side by arbitrary transitions.
`isStuttering` is its negation. Decidability is a separate hypothesis.
A change of state need not count as progress. Each property supplies its own
simplicity tests. For an implementation `I` from `A` to `C`,
`Completeness I isSimpleA isSimpleC` uses `isSimpleA : Test A` for requests
and `isSimpleC : Test C` for realizations. In `Observability I isSimple`,
only the recovery suffix must satisfy `isSimple`. The same implementation
can satisfy one recovery budget and fail another.

Liveness takes `Progress` on both systems. A raw `Test` can designate
atomic steps. Containing a positive number of them gives a progress
criterion when no identity contains such a step.

| English | Agda | Meaning |
|---|---|---|
| complete | `Completeness` | From the current representative, lift every simple abstract transition to a simple concrete one. |
| complete for all transitions | `CompletenessForAllTransitions` | Lift every abstract transition, with arbitrary concrete cost. |
| prefix complete | `PrefixCompleteness` | Realize any requested abstract transition followed by a continuation chosen by the implementation. |
| convertible | `Convertibility` | Move between any specified representations of the same state with identity abstract effect. |
| observable from x | `ObservabilityFrom` | The observability condition holds for executions starting at the specified representative x. |
| observable | `Observability` | Every concrete prefix from j(x) admits a simple suffix making the composite the image under j of a transition from x in O. |
| observable and complete | `ObservabilityAndCompleteness` | Both conditions hold for the simplicity tests fixed on the two systems. |
| boundedly observable | `BoundedObservability` | Recovery has a uniform cost bound. |
| strongly observable | `StrongObservability` | Recovery exists and simple observable futures agree up to the supplied relation. |
| live | `Liveness` | For any initial lag and rooted productive family, match the lag followed by an acceptable effect with an observation of abstract progress followed by a residual. |
| boundedly live | `BoundedLiveness` | Sufficient fresh work after an initial lag yields abstract progress and a new residual. |
| strongly live | `StrongLiveness` | Require the observed concrete effect itself to be acceptable, with no lag at either end. |
| step-complete | `StepCompleteness` | Each specified abstract step has a concrete realization of arbitrary length. |
| progress-preserving for given tests | `ProgressPreservationFor` | If the abstract test can be met, some observed transition meets both tests. |
| progress-preserving | `ProgressPreservation` | Abstract enabledness guarantees an observable transition making progress on both sides. |
| dead-end-free | `DeadEndFreedom` | When abstract progress is enabled, every concrete prefix extends to observable progress on both sides. |
| termination-sound | `TerminationSoundness` | Every reachable concrete state with no progress is observable and has a terminal meaning. |

Total and locally total together are equivalent as obligations to total,
complete for all transitions and convertible. This is mutual implication.
It does not identify different algorithms for choosing lifts. Completeness
for all transitions need not preserve simplicity. This is why we retire
“strong completeness”. See `Lifting.decomposition` for chosen witnesses
and `Lifting.mereDecomposition` for pointwise mere existence.

## Distinctions and open names

* Lock-step would require atomicity on both sides. `StepCompleteness` does
  not impose that condition.
* Dead-end freedom permits a run that always declines an available escape.
  It does not imply liveness.
* Termination soundness requires observability of the terminal state
  itself. It allows a concrete system to run forever. Neither termination
  soundness nor dead-end freedom implies the other in general. See
  [the counterexamples](Towers/Counterexamples/Terminal.agda) and
  [sufficient hypotheses](Towers/Progress/Properties.agda).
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
| weak completeness | [prefix completeness](Towers/Completeness/Base.agda) |
| advancing, non-advancing | progress, stuttering |
| safe transition | simple transition |
| advance preservation | progress preservation |
| determined | locally injective |
| co-liveness | termination soundness |
| relevance | dead-end freedom |
| immediate progress | bounded liveness for the given progress criteria |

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
| boundedly live | bounded response | A bound adds a finite test for violations. |
| progress-preserving for given tests | `ProgressPreservationFor` | If the abstract test can be met, some observed transition meets both tests. |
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

* `isSound` requires j to embed states and be fully faithful, while
  `TerminationSoundness` requires every reachable terminal concrete state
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