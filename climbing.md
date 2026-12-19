# Which properties survive composition?

[Figure 1](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/climbing.scrbl#L237-L266)
labels its third panel *Live*. Its [diagram](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fig-boundedLiveness.pdf)
specifies **bounded** liveness. The [slides](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fci-obt2018.ss#L482-L565)
also name totality, progress preservation and two infinite-run properties.
For those I follow [the thesis](https://fare.tunes.org/tmp/phd/thesis.pdf), §§3.2.2–3.2.4.
All existentials here give witnesses.

| Property | Definition | Identity | Composition and sufficient assumptions |
| --- | --- | --- | --- |
| [Soundness](Towers/Soundness/Properties.agda) | `isSound` | `soundId` | `soundCompose`, no extra assumptions |
| [Totality](Towers/Structural.agda) | `SplitTotal` | `splitTotalId` | `splitTotalCompose`, no extra assumptions |
| [Completeness, all transitions](Towers/Completeness/Properties.agda) | `CompletenessForAllTransitions` | `completeAllId` | `completeAllCompose`, no extra assumptions |
| [Completeness, simple transitions](Towers/Completeness/Properties.agda) | `Completeness` | `completeId` | `completeCompose`, compatible middle tests |
| [Observability](Towers/Observation/Properties.agda) | `Observability` | `observableId`, simple identities | `observableCompose`, lower simple lifting, compatible middle tests and `ComposableTests` for suffixes |
| [Staggered bounded liveness](Towers/Liveness/Staggered/Base.agda) | `StaggeredBoundedLiveness` | `staggeredBoundedId`, test stable under prepending | `staggeredBoundedCompose`, staggered observations and a shared middle test |
| [Staggered liveness](Towers/Liveness/Staggered/Base.agda) | `StaggeredLiveness` | `staggeredLiveId`, test stable under prepending | `staggeredLiveCompose`, staggered observations and a shared middle test |
| [Progress preservation](Towers/Progress/Properties.agda) | `ProgressPreservationFor` | `progressId` | `progressCompose`, lower layer lifts the requested progress transition |
| [Termination soundness](Towers/Progress/Properties.agda) | `TerminationSoundness` | `terminationSoundId` | `terminationSoundCompose`, matching progress structures and lower `SplitFull` |
| [Cuts](Towers/Cuts/Properties.agda) | `AdmitsCuts` | `cutsId` | `cutsCompose`, no extra assumptions |
| [Bounded liveness](Towers/Bounds/Properties.agda) | `BoundedLiveness` | `boundedLiveId` | `boundedLiveCompose`, matching middle test and lower `AdmitsCuts` |
| [Liveness](Towers/Runs/Properties.agda) | `Liveness` | `liveId` | `liveCompose`, matching progress and lower `AdmitsCuts` |
| [Strong liveness](Towers/Runs/Properties.agda) | `StrongLiveness` | `stronglyLiveId` | `stronglyLiveCompose`, lower output qualifies as an upper atomic step |

[Implementation](Towers/Implementation.agda) defines the identity and
composition, upper layer first. The identity proofs use the same test
on both sides. The staggered identity lemmas concern the liveness of
`idImpl`. They do not assert unit laws for the comma construction.
See [the recovery argument](composition.md) for how
completeness supports the composition of observability.

For bounded liveness, choose a measure and a threshold for each system.
For example, use $P(h) = (m \leq \ell_A(h))$ for abstract transitions and
$Q(f) = (n \leq \ell_C(f))$ for concrete transitions. The measures can
take natural or real values. See [the natural-number example](Towers/Examples/Bounds.agda).
The proofs do not use additivity. A family of bounds composes pointwise by
choosing a lower output threshold that meets the upper input threshold.

## Staggered observations

Figure 1 starts the concrete interval exactly at an observation. It ends
the interval *after* an observation, with a residual concrete effect.
Where does the next interval start? Its first state is the endpoint of
that residual. Carry the residual forward as the initial lag.

For an observation $x$, let $d : j(x) → c$ be that lag. Given fresh work
$f : c → z$ meeting the input threshold $Q$, find an observed transition
$g : x → y$ and a residual $e : j(y) → z$ satisfying

$$d \star f = j(g) \star e \qquad P(\phi(g)).$$

```mermaid
flowchart LR
  X["j(x)"] -->|initial lag d| C["c"]
  C -->|fresh work f| Z["z"]
  X -->|"observed effect j(g)"| Y["j(y)"]
  Y -->|residual e| Z
  X -.-> AX["φ(x)"]
  Y -.-> AY["φ(y)"]
  AX -->|"abstract progress φ(g)"| AY
```

The dotted links relate the two views of the same observation. The two
solid routes from $j(x)$ to $z$ must give the same concrete effect.

The test $Q$ applies to $f$ alone. Repeating the construction starts at
$y$ with lag $e$. For successive intervals the two squares give

$$d_0 \star f_1 \star f_2 = j(g_1) \star j(g_2) \star d_2.$$

The middle residual drops out by substitution and associativity alone.
No extra transition is appended beyond the supplied endpoint. The law
accounts for effects. It makes no claim about distinct physical events
when the semantics identifies them.

[The proofs](Towers/Liveness/Staggered/Properties.agda) relate this to
the published diagram. Setting $d$ to the identity recovers the original
bounded guarantee (`startAligned`). Conversely, if prepending any lag
preserves $Q$, apply the original guarantee to $d \star f$ (`allowLag`).
Thus for ordinary additive length thresholds the two single-layer
obligations imply one another. The difference is how we stack layers.

The [staggered span](Towers/Liveness/Staggered/Base.agda) uses the comma
category of the upper concrete leg and lower abstract leg. Its middle
witness is a transition $j_U(x) → \phi_L(y)$, which can be noninvertible.
The lower layer supplies a middle effect meeting $Q$. The upper layer
consumes exactly that effect and passes on its residual. A higher layer
can dictate $Q$, for example by needing two ticks before it can promise
one tick of progress. Neither composition proof requires arbitrary cuts.

For infinite runs we apply the existing strong-liveness proof to positions
that include a lag. The end of the residual must be a supplied position.
The observation may be strictly inside the step, or the initial lag may
already contain the requested progress. With an aligned start
and a prefix-closed family, this yields ordinary liveness
(`startAlignedLive`).

[Parity](Towers/Counterexamples/Parity.agda) separates the two composites.
The upper layer observes zero and the odds. The lower layer visits the
evens. After zero, the pairs (1, 2), (3, 4), … keep making progress one
tick apart. Both layers are live, but the ordinary path pullback has no
further observation. The staggered span records progress between those
pairs. This gives a liveness result for a different span. In particular,
it does not provide a simultaneous observation for migration.

## A missing midpoint

[Skipped](Towers/Counterexamples/Skipped.agda) proves that matching lengths alone do not suffice
in the partial-functor model. The middle chain has ranks 0, 1, 2. The bottom
chain has ranks 0, 2 and includes into the middle. The upper implementation
interprets just 0 and 1 by inclusion. Length is the difference of ranks.

* The lower layer delivers length 2 for every execution of length at least 2.
* The upper layer delivers length 1 for every execution of length at least 2,
  by cutting at 1.
* The composite observes only 0. Its length-2 execution has no observable
  prefix of positive abstract length (`fails`).

`AdmitsCuts` lets the lower implementation realize the upper cut as a prefix of
the **given** concrete execution. Realizing that prefix on some other branch
would not help. The proof appends the remaining two concrete suffixes.
`cutsCompose` lets this hypothesis propagate up a tower.

Use `BoundedLiveness` with progress on both sides for the special case
where a single concrete progress transition must suffice.

For progress preservation the lower layer may choose a different progress transition.
In `progressFails` the upper layer can move to 1, but the lower layer
can only jump to 2, outside the upper domain. Top ranks are 0, 1, 1 in
this example. A sufficient repair is `Completeness` with progress as both
tests. The lower layer then realizes the requested transition exactly.
See `progressCompose` and `completeCompose`.

## Infinite runs

A tree assigns evidence to cumulative transitions from the starting state.
It contains the identity, and each membership witness gives a next permitted
step and membership of the extended transition. An infinite sequence gives such
a tree by recording positions. Conversely one may iterate the extension
witness from the root to select a sequence. For ordinary liveness include all
factorizations of prefixes. From an interior cut one can append the residual
and the next progress step, using closure of progress under precomposition.
Strong liveness keeps the actual positions and takes atomic steps as inputs.

The image tree stores a concrete witness for each middle prefix. Lower
liveness applied to the remaining tree supplies its next step. Upper
liveness selects a node, whose stored witness yields the composite hit.
Liveness uses `AdmitsCuts` to close the image under prefixes. Strong liveness
needs no such closure, but an arbitrary progress block need not be atomic.

## Checking

Use the [pinned dependencies](composition.md#checking-the-proofs) with Agda 2.8.0.

```sh
agda Towers/Counterexamples/MissingLift.agda
agda Towers/Runs.agda
agda Towers/Counterexamples/Skipped.agda
agda Towers/Counterexamples/Parity.agda
```
