# Which properties survive composition?

[Figure 1](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/climbing.scrbl#L237-L266)
labels its third panel *Live*. Its [diagram](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fig-boundedLiveness.pdf)
specifies **bounded** liveness. The [slides](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fci-obt2018.ss#L482-L565)
also name totality, progress preservation and two infinite-run properties.
For those I follow [the thesis](https://fare.tunes.org/tmp/phd/thesis.pdf), §§3.2.2–3.2.4.
All existentials here give witnesses.

| Property | Definition | Composition and sufficient assumptions |
| --- | --- | --- |
| Soundness | `IsSound` requires $j$ to embed states and be fully faithful | `Structural.sound-compose`, no extra assumptions |
| Termination soundness | Every reachable terminal state has a terminal meaning | `termination-sound-compose`, matching progress and lower `SplitFull` |
| Completeness, all transitions | `IsCompleteForAllTransitions` | `complete-all-compose`, no extra assumptions |
| Completeness, simple transitions | `IsComplete` | `complete-compose`, compatible middle tests |
| Bounded liveness | `IsBoundedlyLive` | `bounded-compose`, matching middle test and lower `Cuts` |
| Observability | `IsObservable` | `observable-compose`, lower simple lifting, compatible middle tests and `ComposableTests` for the two suffixes and their composite |
| Totality | `SplitTotal` | `Structural.split-total-compose`, no extra assumptions |
| Progress preservation | `ProgressPreserving` | `progress-compose`, lower layer lifts the requested progress transition |
| Liveness | `IsLive` | `live-compose`, matching progress and lower `Cuts` |
| Strong liveness | `IsStronglyLive` | `strongly-live-compose`, lower output qualifies as an upper atomic step |

Start with [Implementation](Towers/Implementation.agda).
[Completeness](Towers/Completeness.agda) and [Observation](Towers/Observation.agda)
formalize [the recovery argument](composition.md). [Climbing](Towers/Climbing.agda)
covers progress, bounded liveness and cuts. [Runs](Towers/Runs.agda)
handles infinite runs. The order is always upper layer first.
For bounded liveness, choose a measure and a threshold for each system.
For example, use $P(h) = (m \leq \ell_A(h))$ for abstract transitions and
$Q(f) = (n \leq \ell_C(f))$ for concrete transitions. The measures can
take natural or real values. See [the natural-number example](Towers/Examples/Bounds.agda).
The proofs do not use additivity. A family of bounds composes pointwise by
choosing a lower output threshold that meets the upper input threshold.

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

`Cuts` lets the lower implementation realize the upper cut as a prefix of
the **given** concrete execution. Realizing that prefix on some other branch
would not help. The proof appends the remaining two concrete suffixes.
`cuts-compose` lets this hypothesis propagate up a tower.

Use `IsBoundedlyLive` with progress on both sides for the special case
where a single concrete progress transition must suffice.

For progress preservation the lower layer may choose a different progress transition.
In `progress-fails` the upper layer can move to 1, but the lower layer
can only jump to 2, outside the upper domain. Top ranks are 0, 1, 1 in
this example. A sufficient repair is `IsComplete` with progress as both
tests. The lower layer then realizes the requested transition exactly.
See `progress-compose` and `complete-compose`.

## Infinite runs

A tree assigns evidence to cumulative arrows from the starting state.
It contains the identity, and each membership witness gives a next permitted
step and membership of the extended arrow. An infinite sequence gives such
a tree by recording positions. Conversely one may iterate the extension
witness from the root to select a sequence. For ordinary liveness include all
factorizations of prefixes. From an interior cut one can append the residual
and the next progress step, using closure of progress under precomposition.
Strong liveness keeps the actual positions and takes atomic steps as inputs.

The image tree stores a concrete witness for each middle prefix. Lower
liveness applied to the remaining tree supplies its next step. Upper
liveness selects a node, whose stored witness yields the composite hit.
Liveness uses `Cuts` to close the image under prefixes. Strong liveness
needs no such closure, but an arbitrary progress block need not be atomic.

## Checking

Use the [pinned dependencies](composition.md#checking-the-proofs) with Agda 2.8.0.

```sh
agda Towers/Counterexamples/MissingLift.agda
agda Towers/Runs.agda
agda Towers/Counterexamples/Skipped.agda
```
