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
| [Prefix completeness](Towers/Completeness/Properties.agda) | `PrefixCompleteness` | `prefixCompleteId` | `prefixCompleteCompose`, upper observability and lower completeness for compatible middle tests |
| [Observability](Towers/Observation/Properties.agda) | `Observability` | `observableId`, simple identities | `observableCompose`, lower simple lifting, compatible middle tests and `ComposableTests` for suffixes |
| [Progress preservation](Towers/Progress/Properties.agda) | `ProgressPreservationFor` | `progressId` | `progressCompose`, lower layer lifts the requested progress transition |
| [Termination soundness](Towers/Progress/Properties.agda) | `TerminationSoundness` | `terminationSoundId` | `terminationSoundCompose`, matching progress structures and lower `SplitFull` |
| [Bounded liveness](Towers/Liveness/Bounds/Properties.agda) | `BoundedLiveness` | `boundedLiveId` | `boundedLiveCompose`, staggered observations and a shared middle progress criterion |
| [Uniform liveness](Towers/Liveness/Bounds/Properties.agda) | `UniformLiveness` | `uniformLiveId` | `uniformLiveCompose`, staggered observations and matching middle thresholds |
| [Liveness](Towers/Liveness/Properties.agda) | `Liveness` | `liveId` | `liveCompose`, staggered observations and a shared middle progress criterion |
| [Strong liveness](Towers/Liveness/Properties.agda) | `StrongLiveness` | `stronglyLiveId` | `stronglyLiveCompose`, exact matches and a shared middle progress criterion |

[Implementation](Towers/Implementation.agda) defines the identity and
composition, upper layer first. The identity proofs use the same test
on both sides. The staggered identity lemmas concern the liveness of
`idImpl`. They do not assert unit laws for the comma construction.
See [the recovery argument](composition.md) for how
completeness supports the composition of observability.

All liveness variants take progress criteria. Identities never count
as progress, and extending a progressing transition on either side
preserves progress. The identity implementation satisfies liveness
for every such criterion.

For bounded liveness, one option is a positive threshold on a measure
that vanishes on identities and never decreases under extension.
For example, use $P(h) = (m \leq \ell_A(h))$ for abstract transitions and
$Q(f) = (n \leq \ell_C(f))$ for concrete transitions. [ProgressMeasure](Towers/Progress/Measure.agda)
uses natural numbers. Its [threshold family](Towers/Examples/Bounds.agda)
indexes each positive threshold by its predecessor.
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

The criterion $Q$ applies to $f$ alone. Repeating the construction starts at
$y$ with lag $e$. For successive intervals the two squares give

$$d_0 \star f_1 \star f_2 = j(g_1) \star j(g_2) \star d_2.$$

The middle residual drops out by substitution and associativity alone.
No extra transition is appended beyond the supplied endpoint. The law
accounts for effects. It makes no claim about distinct physical events
when the semantics identifies them.

Setting $d$ to the identity recovers Figure 1. Conversely,
prepending $d$ preserves $Q$ by the progress law `transˡ`. We can then
apply the diagram to $d \star f$. The difference is how we stack layers.

The [staggered span](Towers/Liveness/Staggered.agda) uses the comma
category of the upper concrete leg and lower abstract leg. Its middle
witness is a transition $j_U(x) → \phi_L(y)$, which can be noninvertible.
The lower layer supplies a middle effect meeting $Q$. The upper layer
consumes exactly that effect and passes on its residual. A higher layer
can dictate $Q$, for example by needing two ticks before it can promise
one tick of progress. Neither composition proof requires arbitrary cuts.

For infinite runs we apply strong liveness to staggered observations.
The initial lag followed by an acceptable effect must equal the observed
effect followed by the residual. The observation may fall inside a
step, or the initial lag may already contain the requested progress.

[Parity](Towers/Counterexamples/Parity.agda) separates the two composites.
The upper layer observes zero and the odds. The lower layer visits the
evens. After zero, the pairs (1, 2), (3, 4), … keep making progress one
tick apart. The old rule starts at a simultaneous observation and asks
for a hit in a prefix-closed family. Both layers meet it (`layersLive`),
yet their path pullback fails it (`alignedFails`). Even the new rule
fails on that pullback (`exactFails`). Only zero is observed in common.
The staggered span supports both bounded and infinite liveness. A lag
witness alone cannot give a simultaneous observation for migration.

## A missing midpoint

[Skipped](Towers/Counterexamples/Skipped.agda) proves that matching lengths alone do not suffice
in the partial-functor model. The middle chain has ranks 0, 1, 2. The bottom
chain has ranks 0, 2 and includes into the middle. The upper implementation
interprets just 0 and 1 by inclusion. Length is the difference of ranks.

* The lower layer delivers length 2 for every execution of length at least 2.
* The upper layer delivers length 1 for every execution of length at least 2,
  by cutting at 1.
* The path pullback observes only 0. Its length-2 execution has no observable
  prefix of positive abstract length (`fails`).

The staggered composite can pair the upper observation at 1 with the
lower one at 2, retaining the middle effect from 1 to 2.

Use `BoundedLiveness` with progress on both sides for the special case
where a single concrete progress transition must suffice.

For progress preservation the lower layer may choose a different progress transition.
In `progressFails` the upper layer can move to 1, but the lower layer
can only jump to 2, outside the upper domain. Top ranks are 0, 1, 1 in
this example. A sufficient repair is `Completeness` with progress as both
tests. The lower layer then realizes the requested transition exactly.
See `progressCompose` and `completeCompose`.

## Infinite runs

An [infinite trace](Towers/Trace.agda) records the transition at
each step. Each $g_n$ must meet the concrete progress criterion. The
cumulative effect $f_n$ goes from the initial state to the state at
index $n$, with $f_0 = 1$ and $f_{n+1} = f_n \star g_n$.

```mermaid
flowchart LR
  X["x₀"] -->|"g₀"| A["x₁"]
  A -->|"g₁"| B["x₂"]
  B -->|"g₂"| D["x₃"]
  D -->|"g₃"| E["…"]
  X -->|"f₂"| B
  X -->|"f₃"| D
```

The [productive family](Towers/Liveness/Base.agda) expresses the
same extension one step at a time. Start with evidence that the
identity is acceptable. Given any acceptable $f$, productivity
supplies the dotted part of this commuting triangle.

```mermaid
flowchart LR
  X["x"] -->|"acceptable f"| Y["y"]
  Y -.->|"progress g"| Z["z"]
  X -.->|"acceptable f ⋆ g"| Z
```

[The two liveness proofs](Towers/Liveness/Trace.agda) use the diagrams
in opposite directions.

- Given a trace, `Occurs` makes an effect acceptable by exhibiting
  an index where the endpoint and cumulative effect agree with it.
  The index distinguishes repeated visits. Its successor supplies
  the next step.
- Given a rooted productive family, `Unfold.trace` iterates the
  supplied extension function. No choice axiom is needed.
  `Unfold.included` proves that each prefix is acceptable, so a hit
  on this trace gives a hit in the family.

The quantifiers matter. A family can contain other branches, so a
hit somewhere in it need not occur on a particular trace. A guarantee
for **every** family applies to the family of that very trace.

In the [composition proof](Towers/Liveness/Properties.agda), each
acceptable middle effect comes with a concrete witness. The lower
layer proves this middle family productive. The upper layer selects
an acceptable middle effect witnessing abstract progress. Its concrete
witness then gives the composite hit.

For ordinary liveness the same proof applies to staggered observations.
`strong→live` derives ordinary liveness by completing the residual
and taking one fresh step. The combined effect makes progress by
`transˡ`.

## Checking

Use the [pinned dependencies](composition.md#checking-the-proofs) with Agda 2.8.0.

```sh
agda Towers/Counterexamples/MissingLift.agda
agda Towers/Liveness.agda
agda Towers/Counterexamples/Skipped.agda
agda Towers/Counterexamples/Parity.agda
```
