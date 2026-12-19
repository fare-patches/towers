# Thesis correspondence

Run `make check` with the [pinned dependencies](composition.md#checking-the-proofs).
The reference is the chapter *Properties of Implementations* in `10-semantics.tex`.
The span development distinguishes chosen lifts from mere existence.

## Why categories?

We want to unify the zoo of computational formalisms without adding
another species. Each formalism can keep its own account of states,
transitions and effects. We use the categorical structure it already
provides to relate systems, even when the two sides of an implementation
use different formalisms.

### One theory for many notions of effect

A reachability preorder records only whether one state can reach another.
The free category on a labelled transition graph remembers every step.
Between these extremes, we can identify histories that differ only in the
order of independent updates, while retaining the order of writes to a
shared log. Even two computations that return to their starting state
can have different effects.

In each case, states are objects, effects are morphisms, and sequential
execution is composition. We can ask the same question across formalisms.
Given a starting representation and a requested abstract effect, can we
realize that effect concretely? We define
[completeness](Towers/Completeness/Base.agda) once and prove
[its composition law](Towers/Completeness/Properties.agda) once.

Much of the plumbing comes for free. Once we present implementations as
spans of functors, the [general theory of spans](#ordinary-categories-and-wild-bicategories)
supplies identities, composition by pullback, and the laws for regrouping
layers. We can use those laws in every tower. What remains to prove for
each implementation property is whether it survives composition and under
what hypotheses.

None of this requires a canonical representation of a computation.
Which histories count as the same effect? When we identify two
representations, does it matter *how* we identify them? The systems we
study can give different answers to both questions.

### Independent composition without a canonical history

In a categorical product, each component keeps its own effects and their
order. An idle component contributes its identity. The identity laws give

$$(f,1) \star (1,g) = (f,g) = (1,g) \star (f,1).$$

No global schedule is needed to describe the combined effect.
[Completeness and recovery](Towers/Parallel/Properties.agda) follow
componentwise for indexed families with pointwise tests. If the order of
writes to a shared log matters, we must model that interaction explicitly.

Even starting with free histories, we encounter quotients as soon as we
compose independent systems. Take two free categories on one loop each.
Their path pullback over the terminal category gives their product.
The [resulting grid](https://github.com/fare-patches/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/Cubical/Categories/Span/Split/Examples.agda)
has effects in $\mathbb{N} \times \mathbb{N}$. We can read an effect
as a word of east and north steps modulo commutation. We can even pick
a canonical word by putting all east steps first. But that choice cannot
respect composition. The same diagonal would have to be represented by
both east-then-north and north-then-east. Working directly with the
quotient lets us compose effects without ever choosing a word.

### When the identification itself matters

A similar question arises when we stack implementations. The upper layer
supplies a concrete state and the lower layer supplies an abstract state
of the same intermediate system. The [path pullback](Towers/Implementation.agda)
keeps both states and a path identifying them. We can transport data
along that path without first converting both states to a common normal
form. In homotopy type theory, two paths with the same endpoints can
act differently on the data we transport.

For example, [ObservationWitnesses](Towers/Counterexamples/ObservationWitnesses.agda)
gives each state two observation witnesses. By univalence, swapping them
defines a path from the implementation to itself. Transporting the witness
`false` along that loop returns `true`. Transporting it along the constant
loop returns `false`. Knowing the endpoints alone loses that distinction.

Cubical Agda also lets us say when we are done with those distinctions.
In the [wild bicategory](#ordinary-categories-and-wild-bicategories) we
can examine the particular comparison relating two implementations.
To obtain the ordinary category, we take a set quotient by invertible
comparisons. We can then compose equivalence classes without choosing
representatives, and all proofs of equality between two such classes
agree.

## §§3.1 and 3.3.1 — Partiality, soundness and category laws

[Implementation](Towers/Implementation.agda) takes the apex and both
functors as data. A transition in the apex has an abstract interpretation
and a concrete effect. Neither effect needs a canonical decomposition.

### Soundness and fullness of the concrete leg

[Soundness](Towers/Soundness/Base.agda) defines soundness for a span
$A \xleftarrow{\phi} O \xrightarrow{j} C$.
A span is `isSound` when its concrete leg $j$ presents a full subcategory of
$C$. This has two independent requirements.

* On states, $j$ is an embedding. For each concrete state $c$, the type
  of pairs $(x,p)$ with $p:j(x)=c$ is a proposition. This allows
  unobservable states and higher paths between states.
* On transitions, $j$ is fully faithful (`isFullyFaithful`). For every
  $x,y$ in $O$, the map from $O(x,y)$ to $C(j(x),j(y))$ is an
  equivalence. Every concrete transition between the given endpoints
  has a unique lift.

`View.ObservationWitness I c` denotes the fiber
of the concrete leg over $c$. `observationUnique` proves that soundness
makes this fiber a proposition. It may be empty. An implementation can
leave a state unobservable, but it must account for every concrete
transition between observable states, even one passing through
unobservable states.

`soundId` and `soundCompose` prove closure for arbitrary spans. In the
pullback, the second projection inherits both properties from the upper
concrete leg. Composing it with the lower concrete leg gives the result.
[Towers.Examples.Categories](Towers/Examples/Categories.agda) packages these laws as `SoundBicategory` and
its ordinary quotient `SoundCategory`.

For fixed $x,y$ in $O$, `isFull` says that every concrete effect from
$j(x)$ to $j(y)$ has a preimage in $O(x,y)$. Applying $\phi$ to any lift
gives an abstract effect. Fullness alone says nothing about what external
observers can distinguish.

* `isFull` uses Cubical's propositionally truncated existence.
  `SplitFull` supplies a preimage. Both hold for the identity, compose,
  and follow from full faithfulness of $j$.
* `isLocallyInjective` requires equal abstract images whenever the
  concrete images agree, for fixed endpoints. It holds for identities,
  composes, and follows from faithfulness of $j$.

### Interpretation reads the span in reverse

An implementation goes from $A$ to $C$. The thesis reads it backwards
to interpret concrete computations in abstract terms. For a sound span,
this gives the partial functor $\phi \circ j^{-1} : C \rightharpoonup A$.
Here $j^{-1}$ is defined on the full subcategory of observable states.
Each such state has a unique observation witness, and each transition
between them has a unique lift.

Interpreting transitions between **fixed witnesses** requires less.
In [Towers.Interpretation](Towers/Interpretation.agda), `Meaning.fullImage`
is the full image of $j$. It keeps the objects of $O$ and takes all
morphisms from $j(x)$ to $j(y)$ in $C$. The functor `project` is the
identity on objects, and `include` is the identity on each hom-set.
`Meaning.factorization` proves `include ∘F project ≡ j`, and
`Meaning.includeFullyFaithful` proves that `include` is fully faithful.
Both results hold for every span.

If $j$ is full and parallel lifts agree under $\phi$, then
`Meaning.Descent.meaning` interprets the full image in $A$ without choosing
lifts. Its `factor` law states `meaning ∘F project ≡ φ`.
`Meaning.necessary` proves that any such interpretation requires agreement,
and `Meaning.Descent.unique` proves uniqueness on each hom-set.
These hypotheses alone do not give a unique witness for each observable state.

### Anafunctors in either direction

[Makkai (1996)](https://doi.org/10.1016/0022-4049(95)00029-1) introduced
anafunctors for ordinary categories. In the span formulation recalled by
[Roberts (2012, p. 789)](https://emis.de/ft/9145#page=2), the leg over
the source is surjective on objects and fully faithful.

Reading backwards, fully faithful $j$ gives a partial anafunctor from
$C$ to $A$, defined on the observable part of $C$. Between two witnesses
over the same concrete state, the unique lift of its identity is an
isomorphism, so their abstract meanings are isomorphic. If $j$ is
surjective on objects, this interpretation covers all of $C$ without
choosing witnesses. Soundness adds uniqueness up to a path in the fiber.
When $O$ and $C$ are univalent,
full faithfulness already implies this embedding on objects
([`isFullyFaithful→isEmbd-ob`](https://github.com/fare-patches/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/Cubical/Categories/Functor/Properties.agda)).

Reading forwards, totality, local totality and faithfulness of $\phi$
give an anafunctor from $A$ to $C$. Given representatives and lifts,
[`inducedFunctor`](https://github.com/fare-patches/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/Cubical/Categories/Span/Relation/Functor.agda)
constructs an ordinary compiler $A \to C$ directly from the span.
Here the identity of an abstract state lifts to an isomorphism between
its representatives, relating different concrete encodings under $j$.

Partial functors and the graph spans of ordinary functors are both
special cases. An arbitrary span relates concrete and abstract computations.
Observability, completeness and composition still make sense for that relation.

### How soundness can fail

**Omission of effects** violates fullness. In
[Omission](Towers/Counterexamples/Omission.agda), `silentOnly` observes
the only concrete state. Its concrete leg is faithful but admits only
the identity. The concrete machine can also perform an idempotent event.
That event has no lift (`missing`), and no continuation can undo it
(`noRecovery`).

**Confusion of effects** violates faithfulness. In
[Confusion](Towers/Counterexamples/Confusion.agda), the same full
concrete leg maps two distinct apex transitions to the concrete identity.
Changing only the abstract leg reveals two different consequences.

* In `ambiguous`, $\phi$ distinguishes the event from the identity.
  The two lifts give conflicting abstract meanings (`ambiguousMeaning`).
* In `agreed`, $\phi$ identifies the two lifts. They are redundant.
  A functorial interpretation exists (`interpretation`), yet the span
  still fails structural soundness (`agreedNotSound`).

**Confusion of states** violates the embedding requirement. In
[ObservationWitnesses](Towers/Counterexamples/ObservationWitnesses.agda),
each concrete state has two witnesses distinguished by a Boolean.
They agree on the abstract state (`agrees`), and the concrete leg is
fully faithful. Even so, the two witnesses are distinct (`notSound`).

### Ordinary categories and wild bicategories

[Implementation](Towers/Implementation.agda) takes plain categories as systems and uses
the library's path pullback for `_I⋆_`. The left and right unit laws and
associativity are isomorphisms of spans. No simplicity tests are required.

* In `Spans` a 1-cell is a span. A 2-cell maps the
  apexes and supplies a commuting path for each leg.
* In `SpanCategory` a morphism is a class of spans up to
  invertible comparison. The unit and associativity isomorphisms give
  equations in this category. [Category](Towers/Category.agda) also
  constructs decorated versions. In `Forgetful`, `arrowId` and `arrowSeq`
  follow by reflexivity because the decorated operations use the same
  identity and composition.

Why keep the wild version? [ObservationWitnesses](Towers/Counterexamples/ObservationWitnesses.agda)
gives two obstructions. Two Boolean witnesses per state can be exchanged
without changing any underlying transition. By univalence this yields
a nonconstant loop of implementations. One universe higher a comparison
can choose a type as the output observation witness while preserving
every state and arrow. The same Boolean swap then gives a nonconstant
loop of comparisons. An ordinary bicategory requires the comparisons
between fixed 1-cells to form a set. Keeping these comparisons intact
therefore calls for wild hom-categories. We require natural isomorphisms
and the triangle and pentagon paths, with no further higher coherence.

### Adding properties

Cubical's `Decoration` supplies identity and composition operations for
a family of choices. The product
`splitTotalDecoration ×ᴰ splitLocallyTotalDecoration` combines them
componentwise. Applying `decorated` admits all span maps. To preserve
choices of states, start with marked spans. To preserve chosen lifts as
well, use `HomProperty₂` to restrict comparisons by a proposition.

[Towers.Examples.Categories](Towers/Examples/Categories.agda) specializes Cubical's
[`SpansWithChoices`](https://github.com/fare-patches/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/Cubical/Categories/Span/Choices.agda)
as `PreservingTotalLocallyTotalBicategory`. Its homotopy category is
`PreservingTotalLocallyTotalCategory`.

Given an implementation $I$ and witnesses `s : SplitTotal I` and
`l : SplitLocallyTotal I`, use `withChoices I (s , l)` from
`Cubical.Categories.Span.Choices`. It marks an apex object by an abstract
state and a path from its chosen representative to that object.
Composition pairs marks. A comparison acts on marks and preserves
selected transitions. The equivalence `cellChoicesEquiv` identifies
this data with a span map, a path in each fiber carrying the chosen
representative to the target choice, and preservation of selected
transitions. The path includes the proof of meaning.
`cellRepresentatives` extracts it from a comparison.

For a span with choices, `inducedFunctorWithChoices` passes the stored
representatives and lifts to `inducedFunctor`. When $\phi$ is faithful,
each abstract transition has a unique lift between the chosen representatives.
Uniqueness forces these lifts to respect identities and composition.

`Forgetful.bicategory P` and `Forgetful.category P` retain the evidence
on 1-cells and allow every comparison. The identity span map then gives an
invertible comparison between any two choices on the same implementation.
`Forgetful.forgetWitnesses` proves that they give the same morphism in the
quotient, in particular in `TotalLocallyTotalCategory`.

Properties with interface or budget hypotheses qualify once those hypotheses
are guaranteed for every composable pair of the systems under consideration.

### Preserving chosen lifts

[Towers.Examples.Categories](Towers/Examples/Categories.agda) gives the stricter `PreservingLocallyTotalBicategory`
and `PreservingLocallyTotalCategory`. Fix the two observable endpoints. A concrete effect
is selected if lifting its interpretation gives back that very effect.
A comparison must send every selected effect to a selected effect.
Consequently an invertible comparison relates the choices in both
directions. This is stronger than knowing that some lift exists.

In the path pullback an effect is selected precisely when both component
effects are selected. The associator rebrackets those effects, retaining
both matches.

The condition concerns chosen effects at fixed endpoints. It imposes
no condition on the choice of an initial representation by totality.

## §3.2.2 — Completeness

[Completeness](Towers/Completeness/Properties.agda) and [Structural](Towers/Structural.agda)
give the identity and composition proofs alongside the properties.

| Property | Identity | Composition | Sufficient conditions |
| --- | --- | --- | --- |
| Completeness for all transitions | `completeAllId` | `completeAllCompose` | None |
| Completeness for simple transitions | `completeId` | `completeCompose` | Middle tests compatible, automatic for a shared `SimpleSystem` |
| Step completeness | `stepCompleteId` | `stepCompleteCompose` | The lower layer lifts all middle transitions |
| Totality | `Structural.splitTotalId` | `Structural.splitTotalCompose` | None |
| Local totality | `Structural.splitLocallyTotalId` | `Structural.splitLocallyTotalCompose` | None |

Totality means that the interpretation covers every abstract state.
Local totality means that it is full at each fixed pair of representatives.
The table uses chosen witnesses, `SplitTotal` and `SplitLocallyTotal`.
[Structural](Towers/Structural.agda) also provides the mere forms
`isTotal` and `isLocallyTotal` for arbitrary spans.

### Convertibility

`Convertibility` lifts the identity along a specified equality of meanings.
[The lifting theorem](Towers/Lifting.agda) `Lifting.decomposition` proves the two implications between totality
with local totality and totality with completeness for all transitions
and convertibility. `Lifting.mereDecomposition` proves the same
statement with existence truncated separately at each request.
First realize the requested transition, then convert
its endpoint to the required representative. Neither operation guarantees
simplicity. This is why the old term “strong completeness” was misleading.

### Prefix completeness (formerly weak completeness)

Progress preservation lets the implementation choose how to make progress.
[Prefix completeness](Towers/Completeness/Base.agda) lets the caller
specify a direction. Given a request
$h$, the implementation must realize $h \star k$ for some continuation $k$
of its choosing. For example, a request to print “hello” permits printing
“hello!” if the effects compose by concatenation. Printing “goodbye” alone
would make progress but would fail that request. Exact completeness requires
the effect “hello” itself.

Factorization alone cannot guarantee a stopping point immediately after $h$.
The identity implementation chooses the identity continuation.
For the ordinary pullback, [`prefixCompleteCompose`](Towers/Completeness/Properties.agda)
proves composition when both layers are prefix complete, the upper
layer is observable, and the lower layer can lift the upper layer's
simple recovery suffixes exactly.

1. The upper layer realizes $h \star k$ with middle effect $m$.
2. The lower layer realizes $m \star d$, overshooting by $d$.
3. Starting at the upper observation reached by $m$, apply upper
   observability to $d$. This yields a simple suffix $s$ and an
   upper transition with middle effect $d \star s$ and abstract effect $u$.
4. Lower completeness lifts $s$ exactly from the lower endpoint.

Both layers now agree on $m \star d \star s$. The resulting abstract
effect is $h \star (k \star u)$, so the requested prefix survives.
Neither overshoot needs to be simple. This proof never combines two
simple suffixes.

[The three properties together](Towers/Observation/Composition.agda)
are closed under identity and composition on `SimpleSystem`s. Closure
of simplicity under composition enters there through the separate
proof of observability.

#### Why totality alone does not suffice

Take the middle chain 0 → 1 → 2. The upper layer observes the full
subcategory on 0 and 1. The lower layer has the same three states as
the middle, with just 0 → 2 and 1 → 2 besides identities. It interprets
0 → 2 as the composite through 1. Both layers are total and prefix
complete. In particular, the lower layer can answer a request for
0 → 1 by overshooting to 2. But from 0 the composite can only stay at
0, since 2 is invisible above. The representative of 1 exists and is
unreachable from 0. [`upperNotObservable`](Towers/Counterexamples/Overshoot.agda)
pinpoints the failure of step 3. From 2 there is no return to an upper
observation, even if every transition counts as simple.

#### Carrying the overshoot into the next request

[Staggered prefix completeness](Towers/Examples/StaggeredPrefixCompleteness.agda)
allows the observation to be ahead of the caller by an admissible effect
$e : a → φ(x)$. For **every** request $h : a → z$, find an observation
transition $f : x → y$ and an admissible $k : z → φ(y)$ satisfying

$$e \star φ(f) = h \star k.$$

The upper layer answers the request with the original $e$. The lower
layer receives the upper concrete effect as its request and the current
middle lag as its own initial overshoot. Its answer supplies the new
middle lag. The proof never composes two admissible lags.

In [the example](Towers/Examples/Overshoot.agda), the middle lag
may be at most one tick. The request 0 → 1 now succeeds with the upper
layer at 1, the lower at 2 and lag 1 → 2. Two such ticks would exceed
the bound. The original path pullback still fails.

This guarantee has a cost. The caller can request a different branch
from the point *before* the overshoot. Even the identity fails on a
fork with no common successor if the first branch is an admissible
overshoot ([`identityFails`](Towers/Counterexamples/Overshoot.agda)). Recovering an observation before the
caller chooses a request would give a different contract.

## §3.2.3 — Progress and liveness

[Liveness](Towers/Liveness/Base.agda) allows an observation to leave a
residual effect. The next interval begins with that residual.
[Strong liveness](Towers/Liveness/Properties.agda) requires the observed
concrete effect itself to be acceptable. `strong→live` proves that strong
liveness implies liveness. The fresh transition makes progress, so
prepending the residual preserves progress by `transˡ`.

The [infinite-trace diagram](climbing.md#infinite-runs) still applies.
Each step carries its own morphism. For ordinary liveness, the initial
lag followed by a finite trace prefix must equal the observed effect
followed by the new lag. Strong liveness requires the observed effect
to equal the prefix itself. [`traceLiveness` and
`strongTraceLiveness`](Towers/Liveness/Trace.agda) prove that quantifying
over all such traces gives the same obligations as quantifying over all
rooted productive families. The proofs use neither free histories nor
sethood of states.

The [choice of categories](#why-categories) determines how a step
can factor. In the grid, east and north are both prefixes of
the same diagonal. Either factorization may witness progress. If the
physical order matters, the system must record it in the effect.

[Staggered observations](climbing.md#staggered-observations) let us
compose liveness using a progress criterion inherited from above.
Strong liveness composes with exact matches. Requiring exact matches
for ordinary liveness can lose progress on
[finite intervals](Towers/Counterexamples/Skipped.agda) and
[infinite runs](Towers/Counterexamples/Parity.agda).

[Bounds](Towers/Liveness/Bounds/Base.agda) tests fresh work separately
from the initial lag. Use `BoundedLiveness` for the one-transition
condition. `UniformLiveness` supplies a concrete
threshold for every abstract threshold. `boundedLive→live` needs evidence
that executions reach the threshold. Positive real increments alone can
have a finite sum. `countDiverges` extracts a segment of any finite
length. `BoundedStrongLiveness` at index $n$ requires a hit at a boundary
of every segment of $n+1$ progressing transitions.
`MeasuredStrongLiveness` applies to segments of any length whose
[measure](Towers/Progress/Measure.agda) reaches $t+1$ units. The measure
depends only on the composite transition. Since progressing transitions
compose, the same nonempty segment can also be supplied as one step.
In that case only the two endpoints are available for the hit.
[The bound proofs](Towers/Liveness/Bounds/Properties.agda) include
`boundedStrongLive→strongLive` and composition of uniform thresholds.

### Atomic steps and progress

A transition can contain an atomic step without being atomic itself.
[`ContainsAtLeast C atomic n`](Towers/Progress/Atomic.agda) supplies a
factorization with $n$ designated occurrences. Other effects may precede,
separate or follow them. Prepending or appending any effect preserves
the witness. The zero threshold includes every identity. Every positive
threshold gives a progress criterion provided no factorization of an
identity contains a designated step. In Agda, `atomicProgress` takes the
predecessor of the threshold, so passing zero gives the one-step criterion.

This count depends on the factorization. In the
[idempotent event example](Towers/Counterexamples/Terminal.agda), repeating
the event gives the same effect. That effect admits a factorization with
arbitrarily many occurrences. Recovering a physical event count would
require a semantics that remembers it.

[`segment→contains`](Towers/Liveness/Bounds/Properties.agda) converts a
segment of $n$ progressing transitions into a containment witness
by taking one designated occurrence from each transition. The
transitions themselves can contain other effects. `atomicDiverges`
therefore shows that productivity for the one-occurrence criterion
suffices to reach every positive containment threshold.

## §3.2.4 — Termination soundness and dead-end freedom

[Progress](Towers/Progress/Properties.agda) proves that termination soundness composes with
matching progress structures and `SplitFull` on the lower concrete leg.
The identity has the same progress test on both sides (`terminationSoundId`).
For composition, the lower terminal witness gives the endpoint. Lifting the prefix between
the fixed endpoints gives a middle transition to which the upper theorem
applies. Soundness of the lower layer supplies these lifts.
`TerminationSoundness` requires every reachable terminal
concrete state to be observable with terminal meaning. Terminal means
there is no outgoing progress transition. Identities are always available.

`DeadEndFreedom` (formerly relevance) requires that when the starting
meaning permits progress, every concrete prefix extends to observable
progress on both sides. Taking the empty prefix gives progress preservation.
For the identity, `deadEndFreeId` assumes that progress is decidable
and that stuttering preserves enabledness. For the converse, recovery must yield progress on both sides or leave
abstract progress enabled (`ProgressOrEnabled`).

[Terminal](Towers/Counterexamples/Terminal.agda) separates the two properties.

* A terminal abstract state makes dead-end freedom vacuous. A concrete
  transition to an invisible terminal state still violates termination soundness.
* A repeatable concrete event interpreted as identity makes termination soundness
  vacuous. The abstraction has a possible move, but the implementation
  never makes it. This violates both dead-end freedom and liveness.

`progressPreserving→terminationSound` needs terminal observability. Recovery and
reflection of observation along stuttering transitions suffice for that
premise (`observableProgressPreserving→terminationSound`). Conversely,
`terminationSound→deadEndFree` assumes recovery, `ProgressOrEnabled`,
unique observation witnesses, decidable concrete enabledness and reflection
of concrete progress at observable endpoints. These hypotheses suffice
without assuming that state spaces are sets.

## §3.2.5 — Observability

When identities are simple, `observableId` appends the identity at the
endpoint. The same proof gives `boundedObservableId` if the budget
also admits identities. `observableCompose` allows separate tests for lower recovery, lower
lifting and composite recovery. For subadditive costs,
`boundedObservableCompose` adds the two concrete budgets.

[Towers.Examples.Categories](Towers/Examples/Categories.agda) uses the
[composition laws](Towers/Observation/Composition.agda)
to construct `ObservableAndCompleteCategory` for
systems with a shared middle test and simple transitions closed under
identity and composition. Before quotienting, `ObservabilityAndCompleteness`
supplies witnesses for both recovery and exact lifting. Comparisons may forget these choices.

In an arbitrary span the recovered concrete execution must be the image
of an apex transition from the given representative. `forgetEffect` forgets
that transition to obtain endpoint recovery. `liftRecovery` reconstructs it
given `SplitFull`. [Omission](Towers/Counterexamples/Omission.agda) shows why the
distinction matters even with a single state.

[Observation](Towers/Observation/Base.agda) defines restricted, budgeted and
strong variants. Strong observation gives a meaning on reachable states
independent of the recovery up to the supplied relation. Agreement with
the original interpretation uses simple identities. The identity case (`stronglyObservableId`) needs
simple futures to agree modulo that relation. [Composition](composition.md)
covers ordinary recovery and its counterexample.

## §§2.3 and 3.3 — Parallel systems

[Parallel](Towers/Parallel/Properties.agda) constructs independent products and proves
componentwise completeness and recovery. An external barrier resembles a runtime
asking selected threads to stop for garbage collection. For each selected
component, `Barrier.synchronize` returns the observation transition and
a proof that it accounts for the interrupted computation followed by
the simple recovery suffix. Unselected components perform the identity
during recovery, regardless of what they did before the barrier.
The proof assumes identities are simple. It does not assume the product can
execute on an arbitrary shared machine.

## Remaining work

Audit the stronger liveness and observation variants individually for
composition and hypotheses. Formalize the general control constructions,
communication constraints and the remaining examples from Chapter 2.
This development does not cover later thesis chapters.

### Future work — Independently chosen safe points

A compiler built as a whole can arrange for adjacent layers to reach
safe points together. Independently developed layers may each offer
frequent safe points without ever agreeing on one again. The current
`Implementation` uses one span for both observation and realization.
Its ordinary composition by path pullback aligns the two middle states.
We will retain that model while investigating how to compose layers
whose safe points need not coincide.

Let $U$ implement $A$ in $M$ and $L$ implement $M$ in $C$. Write $x$
and $y$ for witnesses in the upper and lower layers respectively. The
direction of the simple middle transition depends on which way we travel.

| Operation | Middle transition | What it accomplishes |
| --- | --- | --- |
| Climb by observation | $φ_L(y) → j_U(x)$ | Advance from the state reported below to one observable above. |
| Descend by realization | $j_U(x) → φ_L(y)$ | Advance from the state requested above to one realizable below. |

These directions suggest two comma constructions with admissible lags.
[Staggered liveness](Towers/Liveness/Staggered.agda) already uses the
second direction. A future *skew implementation* might carry separate
observation and realization spans, with laws relating their round trips.
An open question is whether those laws amount to an adjunction. We
should determine when using the same span twice with exact matches
recovers the aligned theory and its composition laws.

The round-trip laws must account for effects. Suppose climbing commits
us to a simple middle transition $s$ and descending advances by a
further simple transition $r$. The middle computation must account for
$s \star r$, even when the composite exceeds either simplicity budget.
Resuming in place requires a continuation from the interrupted concrete
state. Migration may instead construct a fresh representation on another
system. Both must respect the effects committed to during observation.

Often the point of choosing a simplicity criterion is to keep the skew
small enough that, after a round trip, the caller can pick up where it
left off without tracking the skew. Sometimes the round trip restores
the original state with identity effect. In other cases it suffices that
the caller can resume the same computation with the same observable
effects. For example, a runtime may finish internal bookkeeping while
the program remains at the same instruction. This guarantee depends on
what the caller can observe and do next. A bound of one instruction
alone still permits an irreversible output or a choice of branch.

## Diagram audit

The identifiers below refer to the supplied `diagram-db.lisp`. Black data
are inputs and blue data are witnesses. Check each diagram against
the definition in its subject module, including which endpoint is fixed.

| Diagram | Agda reading and editorial action |
| --- | --- |
| `soundness`, `completeness` | The original full inclusion satisfies `isSound` exactly for proposition-valued observation. The reverse direction uses `CompletenessForAllTransitions`. Neither carries a simplicity budget. |
| `totality`, `fullness` | `SplitTotal`, `SplitLocallyTotal`. Rename the second in the thesis. Both concrete endpoints are inputs for local totality. |
| `step-completeness` | [`StepCompleteness`](Towers/Completeness/Base.agda) limits the request to A₁ and allows arbitrary C. The lower layer may need to lift a non-atomic effect. |
| `weak-completeness` | Rename to `PrefixCompleteness`. Composition uses upper observability and lower completeness for compatible middle tests. Totality alone fails (§3.2.2). |
| `non-advancing-preserves-observability` | `PreservesObservation` supplies the endpoint for stuttering transitions. The additional Aˢ conclusion is outside this property. The reversed diagram describes [`BackwardLifting`](Towers/Completeness/Base.agda), which fixes the final observation and requires an observable source. Give it a separate statement if intended. |
| `liveness`, `bounded-liveness` | Interior cuts are permitted. A single progress transition is the special bound discussed above. |
| `strong-liveness`, `bounded-strong-liveness` | Use the supplied boundaries between progressing transitions. [`MeasuredStrongLiveness`](Towers/Liveness/Bounds/Base.agda) requires the measure of the composite effect to reach a positive threshold (index t means t + 1 units). [`measured→counted`](Towers/Liveness/Bounds/Properties.agda) requires every segment of the specified length to meet that test. |
| `relevance`, `advance-preservation` | The abstract progress transition in the premise witnesses enabledness. The output transition can differ. Dead-end freedom tests the whole extended concrete arrow. The terminal counterexample satisfies `PreservesObservation`. |
| `observability`, `observability-3` | Only the suffix is constrained. An observable endpoint suffices given `SplitFull`. Otherwise require an apex transition for the whole composite. The two suffixes must compose into an accepted suffix. Their tests may differ. |

The thesis calls the concrete inclusion injective. Agda permits distinct
witnesses of observability for one state. Require proposition-valued fibers
when literal injectivity of the inclusion on objects is intended.
