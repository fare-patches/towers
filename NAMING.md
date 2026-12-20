# Naming in Towers

A **computation** is a category. Its objects are **states** and its morphisms are
**transitions**. A test may designate some transitions as atomic **steps**.
A transition can have several factorizations into steps, or none.

An [implementation](Towers/Implementation.agda) of an abstract computation A
in a concrete computation C is a span
$A \xleftarrow{\phi} O \xrightarrow{j} C$. Read the implementation from
abstract to concrete. Each representative $x$ in $O$ has an abstract
meaning $\phi(x)$ and a concrete state $j(x)$.

## Structural properties

The [structural properties](Towers/Structural.agda) read the span as a relation from A to C.
**Total** asks whether every abstract state has a concrete representative.
**Surjective** asks whether every concrete state has an abstract meaning.

**Locally** fixes two representatives $x,y$ in $O$ and asks the same
question about transitions between their images. For example, local
totality lets the caller specify both representatives before requesting
a lift. Completeness lets the implementation choose the final representative.

The Cubical column gives the corresponding names in
`Cubical.Categories.Span.Relation` or the functor API. In the table,
$f,g$ are transitions from $x$ to $y$ in $O$.

| Towers | Cubical | Condition |
| --- | --- | --- |
| `isTotal` | `isLeftTotal` | Every abstract state lies in the image of φ. |
| `isSurjective` | `isRightTotal` | Every concrete state lies in the image of j. |
| `Functionality` | `RightUnique` | φ(x) ≡ φ(y) implies j(x) ≡ j(y). |
| `Injectivity` | `LeftUnique` | j(x) ≡ j(y) implies φ(x) ≡ φ(y). |
| `isLocallyTotal` | `isLocallyLeftTotal` | Every transition from φ(x) to φ(y) lifts along φ. |
| `isFull` | `isLocallyRightTotal` | Every transition from j(x) to j(y) lifts along j. |
| `isLocallyFunctional` | `isLocallyRightUnique` | φ(f) ≡ φ(g) implies j(f) ≡ j(g). |
| `isLocallyInjective` | `isLocallyLeftUnique` | j(f) ≡ j(g) implies φ(f) ≡ φ(g). |
| `isFaithful` | `isFaithful j` | j(f) ≡ j(g) implies f ≡ g. |
| `isFullyFaithful` | `isFullyFaithful j` | j induces an equivalence on each hom-set. |

An `ObservationWitness c` consists of a representative $x$ and a path
$j(x) ≡ c$. `Injectivity` allows several witnesses for $c$ provided their
abstract meanings agree. [`isSound`](Towers/Soundness/Base.agda) requires
j to embed states and be fully faithful. The embedding makes any two
witnesses for $c$ equal, even when the state spaces have higher paths.

## Existence and choices

* `isTotal`, `isSurjective`, `isLocallyTotal` and `isFull` assert existence
  for each state or transition separately. `SplitTotal`, `SplitSurjective`,
  `SplitLocallyTotal` and `SplitFull` supply the corresponding choices.
* [`Completeness`](Towers/Completeness/Base.agda) and `Convertibility`
  supply witnesses by default. `isComplete` and `isConvertible` apply
  propositional truncation to each answer separately.
* `Injectivity` and `Functionality` return paths between states.
  Different paths can carry different information.

## Dynamics

A [test](Towers/Test.agda) classifies transitions and may supply evidence.
In `Completeness I isSimpleA isSimpleC`, the abstract test limits transitions
and the concrete test limits realizations. In `Observability I isSimple`,
only the recovery suffix must pass the test.

### Realization and observation

| Agda | What the implementation supplies |
| --- | --- |
| `Completeness` | A simple concrete realization of each simple abstract transition from the given representative. |
| `CompletenessForAllTransitions` | A realization of every abstract transition, with no simplicity restriction. |
| `StepCompleteness` | A concrete transition realizing each designated abstract step. The concrete transition may be composite. |
| `PrefixCompleteness` | A realization of the given abstract transition followed by a continuation chosen by the implementation. |
| `Realizability` | Prefix completeness with a simple abstract overshoot, equivalently observability of the converse span. |
| `Convertibility` | A transition with identity abstract effect between specified representatives of the same abstract state. |
| `ObservabilityFrom` | For each concrete prefix from j(x), a simple suffix and a transition from x in O whose concrete effect equals the prefix followed by the suffix. |
| `Observability` | `ObservabilityFrom` for every starting representative x. |
| `BoundedObservability` | Observability with a uniform bound on the cost of the recovery suffix. |
| `StrongObservability` | Observability plus agreement of the meanings of all simple recoveries up to a supplied relation. |

### Progress and termination

A [`Progress`](Towers/Progress/Base.agda) criterion excludes identities.
Prepending or appending any transition to a progressing transition
preserves progress. `isStuttering` means that progress is impossible for
that transition. A state is **enabled** if some outgoing transition makes
progress, and **terminal** if none does.

| Agda | Guarantee |
| --- | --- |
| `ProgressPreservation` | If the abstract state is enabled, some observed transition makes progress on both sides. The implementation chooses which one. |
| `ReflectsProgress` | Every transition in O whose concrete effect makes progress also makes abstract progress. |
| `DeadEndFreedom` | If the starting abstract state is enabled, every concrete prefix extends to an observed transition making progress on both sides. |
| `TerminationSoundness` | Every concrete terminal state reachable from an observation has an observation witness with terminal abstract meaning. |

### Liveness

A [productive family](Towers/Liveness/Base.agda) supplies a progressing
extension of every acceptable effect. A rooted family accepts the identity.
A **lag** is the concrete transition from the last observation to the
current state.

| Agda | Guarantee |
| --- | --- |
| `Liveness` | For every initial lag and rooted productive family, the lag followed by some acceptable effect factors into an observation of abstract progress followed by a new lag. |
| `StrongLiveness` | The observed effect itself belongs to the rooted productive family and makes abstract progress. |
| `BoundedLiveness` | Every fresh transition meeting the concrete threshold after the initial lag yields abstract progress and a new lag. |
| `UniformLiveness` | For each abstract threshold, supply a sufficient concrete threshold. |
| `BoundedStrongLiveness` | Observe abstract progress at a boundary of every segment of the specified number of progressing transitions. |
| `MeasuredStrongLiveness` | Observe abstract progress at a boundary whenever the measure of the segment's composite effect reaches the threshold. |

## Skew implementations

A [skew implementation](Towers/Skew/Base.agda) has two spans with
independent witnesses. `realize` goes from A to C and `observe` from
C to A. In the forward direction, realizing a state and then observing
it may advance its meaning. Every abstract transition in that sequence
goes from the earlier meaning to the later one.

* [`isSkewSound`](Towers/Skew/Soundness.agda) requires both legs into C
  to be full embeddings, the right leg of realization and the left leg
  of observation. The two spans can still disagree on a shared state.
* [`isEffectMeaningUnique`](Towers/Skew/EffectMeaning.agda) says that
  every concrete run from a fixed realization to a fixed observation
  has exactly one abstract interpretation, including its evidence.
  This survives comma composition. The
  [flag example](Towers/Counterexamples/SkewUnit.agda) shows why the
  witnesses, including their lags, matter. With skew soundness as well,
  `recoverAtCheckpoint` only needs a concrete recovery transition and
  mere observability of its endpoint to report the whole effect.
* [`commaAligned`](Towers/Skew/Alignment.agda) stores simple abstract
  and concrete lags in the realization and observation apexes respectively.
  `ObservabilityAndRealizability` gives `ExactSwitches` in both directions.
  Switching starts at the representative reached. Continuing on the same
  side from the earlier state may require a residual.
* [`After`](Towers/Skew/Lag.agda) records a transition, evidence that
  it passes a test and the result at its destination. `TotalAfter`
  supplies such an answer for every input. Its two specializations
  are `TotalRealization` and `TotalObservation`.
* [`commaCompose` and `commaComposeWithLag`](Towers/Comma.agda) let
  adjacent layers observe at different safe points. The first admits
  any forward transition between them. The second tests that transition.
  [`Budgeted`](Towers/Skew/Budget.agda) uses independent tests going up and down.
  [`afterComposeEquiv`](Towers/Skew/Totality.agda) identifies successive
  answers in the two layers with an answer in the composite.
* [`ForwardObservation`](Towers/Skew/Forward.agda) accounts for a run
  from a realization through a small suffix to an observation.
  `TransitionCorrespondence` relates abstract and concrete effects.
  It may admit several explanations or none. At the chosen checkpoint
  `ForwardObservation` must supply one. For aligned spans, `alignedEffects`
  requires one apex morphism to witness both effects.
* [`DirectPrefix`](Towers/Skew/Totality.agda) pairs a representative
  with a tested transition to its meaning. `afterPrefixIso` identifies
  this with `AfterPrefix`, retaining all witnesses and paths.
* [`BoundedReturn`](Towers/Skew/Discrepancy.agda) bounds both the concrete
  delay and its abstract effect at a given realization. `forwardTrip`
  combines the latter bound with the initial prefix. `reverseSkew`
  exchanges the spans to study the other direction. `alignedReturn`
  reuses the original witness, so both effects are identities.
* A [`BoundedSwitch`](Towers/Skew/Switch.agda) handles an admitted input,
  with separate bounds on the recovery and the reported effect. `TwoWay`
  supplies one switch in each direction. For `twoWayCompose`, each
  receiving layer must accept the interface lag followed by the effect
  reported by its neighbor. Admitting identities gives `bothReturns`.
* [`lagAssoc` and `switchAssoc`](Towers/Skew/Laws.agda) reassociate the
  spans and their chosen answers. Identity lags allow insertion of an
  identity layer. [The flag example](Towers/Counterexamples/SkewUnit.agda)
  shows why removing it can fail with endpoint-preserving span maps.
* A [`Residual`](Towers/Skew/Residual.agda) continues a given transition
  after an initial lag. The remaining work after the lag must give the
  same effect as the transition followed by the allowed final lag.
  [The chain example](Towers/Examples/Residual.agda) skips a state
  that has no representative in either direction.
* [`Resumption`](Towers/Skew/Resumption.agda) reaches a realization of
  the exact observed meaning. `resumePrefix` then uses prefix completeness
  to realize an abstract transition with possible overshoot.
* [`ExcursionThroughAbstract`](Towers/Skew/Excursion.agda) supplies
  `takeHome`. The caller specifies the starting observation,
  the destination representative and the abstract transition. The result
  is a concrete transition between those endpoints. `SimpleRealization`
  relates the abstract and concrete simplicity tests.
* [`ExcursionThroughConcrete`](Towers/Skew/Excursion.agda) supplies
  `takeHome`. Given a starting realization, a final observation
  and a concrete transition, it computes the abstract effect naturally
  in both endpoints. This is `Excursion (reverseSkew I)`.
  For aligned implementations, full faithfulness of the concrete leg
  suffices. [`observedEffectsCompose`](Towers/Skew/EffectMeaning.agda)
  proves that taking the graph of this operation respects composition.
* Both directions share the `Excursion` record. `takeHome` returns the transition
  at the home level. `before` and `after` move the departure and return
  boundaries. `commute` combines them to transport a commuting square.[^excursion-functors]

[^excursion-functors]: One could start with functors and obtain the span
    case via the functors induced by each span. For $X \xleftarrow{p} S \xrightarrow{q} Y$, restrict along $p$ and left Kan extend along $q$
    to go from $[X,\mathbf{Set}]$ to $[Y,\mathbf{Set}]$. Passing to
    opposite categories gives the direction of Grandis’s two forward
    units. We work directly with spans to retain the chosen witnesses
    and check their lag budgets. See [Grandis2005 and Baumann2025](towers.bib).

### Adjunctions and simple transitions

* [`excursionThroughAbstractEquiv`](Towers/Skew/Excursion/Properties.agda) identifies
  an excursion through the abstract level with a natural transformation between the outer
  legs of observation followed by realization, composed by comma.
  `excursionThroughConcreteEquiv` applies the same result to the reversed implementation.
  Neither equivalence requires an adjunction.
* [`AdjunctionUpToSimple`](Towers/Skew/Transposition.agda) is an optional
  law on transitions between specified representatives. Realization goes
  down. Interpretation goes up and may finish at a later representative.
  The forward move is natural in the destination and independent of the
  transition. Its abstract and concrete effects must both be simple.
  The laws `abstractRoundtripRecovery` and `concreteRoundtripRecovery`
  require translation and back-translation to recover the original
  transition followed by the corresponding leg of that move.
* [`interpretAfterObservation`](Towers/Skew/Interpretation.agda) builds
  the upward translation from observation full faithfulness and a
  compatible choice of checkpoints. Continue concretely to the checkpoint,
  interpret the whole run, then advance abstractly to the required meaning.
* [`alignedAdjunction`](Towers/Skew/AlignedAdjunction.agda) translates
  effects between represented endpoints when both legs are fully faithful.
  [Termination soundness](Towers/Counterexamples/Terminal.agda) is independent
  of these recovery laws.
* [`adjunctionCompose`](Towers/Skew/AdjunctionComposition.agda) gives
  sufficient conditions for composition. `AdvanceLag` carries the realization
  lag forward along the two advances, respecting changes of representation.
  `wrap` surrounds a middle effect with the observation and realization lags
  and appends the lower advance. If this determines a unique factorization
  of every such transition, interpretation recovers the middle effect.
  [Even identity layers](Towers/Counterexamples/SkewUnit.agda) can fail
  to compose when the permitted lags outrun the outer simplicity budget.
* For [graph spans](Towers/Skew/Graphs.agda), observation O and
  realization R give a unit from the concrete identity to R after O
  and a comparison from O after R to the later abstract state.
  Both triangles give the specified advance. With identity advance
  and simple identities we recover Cubical's ordinary O ⊣ R in both
  directions. [The flag example](Towers/Examples/Adjunction.agda)
  needs a genuine advance and distinguishes two effects at one state.
  A second example erases that distinction. It admits an excursion
  through the abstract level but cannot satisfy the recovery laws with a silent lag.
* [`leftAdjunction` and `rightAdjunction`](Towers/Skew/Unitors.agda)
  concern a different pair of operations. On the comma apexes,
  removing an identity layer is left adjoint to inserting it on the
  left, and right adjoint to inserting it on the right. The lag
  compares the displaced endpoints and retains its simplicity witness.

### Counterexamples

* [`composeExact`](Towers/Counterexamples/ExactComposition.agda) matches
  middle states by a path. Both apexes can be empty even when
  [comma composition succeeds](Towers/Examples/Skew.agda).
* [`UnitCell` and `CounitCell`](Towers/Counterexamples/SpanAdjunction.agda)
  use ordinary span composition. Together they force all realizations
  of one abstract state to agree on the concrete state.

## Homonyms

* **Soundness.** In Towers, `isSound` says that the concrete leg presents
  a full subcategory. `TerminationSoundness` says that reachable concrete
  terminal states have terminal abstract meanings. In programming language
  semantics, type soundness typically guarantees that well-typed programs
  cannot get stuck.
* **Progress and preservation.** In a type soundness proof, progress says
  that a closed, well-typed term is a value or can step. Preservation
  (subject reduction) says that a step preserves its type. In Towers,
  `ProgressPreservation` asks whether an enabled abstract computation
  can make observable progress at both levels.
* **Totality.** A total implementation represents every abstract state.
  A total implementation may run forever. Total correctness of a program
  requires termination on every input satisfying its precondition.
* **Completeness.** A complete implementation can realize each permitted
  abstract transition. A complete category has all small limits.
* **Realizability.** In Towers, a witness of `Realizability` takes a
  representative and an abstract transition and realizes that
  transition up to a simple abstract suffix. Kleene's number
  realizability explains what counts as computational evidence for an
  arithmetic formula.
* **Observability.** In Towers, a simple suffix must make the whole
  interrupted execution interpretable. In control theory, observability
  asks whether the initial state can be inferred from the inputs and
  outputs over time.
* **Liveness.** In Towers, continuing concrete progress must eventually
  yield abstract progress. In compiler analysis, a variable is live if
  some continuation may read its current value before overwriting it.
* **Convertibility.** In Towers, one representative can be changed into
  another while the abstract effect is the identity. In the lambda calculus,
  two terms are β-convertible if a sequence of β-reductions and their
  inverses connects them.

## Writing Agda

### Cubical conventions

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).
Use camel case, starting types with an uppercase letter, terms and lemmas
with a lowercase letter, and propositional properties with `is`.
In split modules, keep theorems requiring extra imports in `Properties`.
Reserve public imports for re-export modules.

### Towers conventions

* Start each module with a short statement of the computational problem
  and what the construction does. Follow it with a short example, then
  relate it to familiar categorical constructions when applicable.
* Keep shared proofs with the objects they describe. Use the names unit
  and counit where the corresponding adjunction is explicit.
* Keep equations concise. Explain the roles of unfamiliar variables
  where they first appear, especially what each witness records and
  which state a result describes. See [Skew.Lag](Towers/Skew/Lag.agda).
* In `U I⋆ L`, write the upper layer first. Use `Upper`, `Lower` and
  `Composite` for the property modules and `VU`, `VL` and `VC` for their
  respective views. For example, `VL.φ` interprets lower transitions.
* Use `<Property>Bicategory` and `<Property>Category` for
  [combinations of properties](Towers/Examples/Categories.agda).
  Comparisons may ignore chosen witnesses unless the name starts with
  `Preserving`.
* Reserve `Strong` for a variant that implies the ordinary property.
