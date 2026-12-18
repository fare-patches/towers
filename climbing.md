# Which properties survive composition?

[Figure 1](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/climbing.scrbl#L237-L266)
labels its third panel *Live*. Its [diagram](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fig-boundedLiveness.pdf)
specifies **bounded** liveness. The [slides](https://github.com/fare/climbing/blob/458ceaa875fc8791237f7c9c992d7821c4b24072/fci-obt2018.ss#L482-L565)
also name totality, advance preservation and two infinite-run properties.
For those I follow [the thesis](https://fare.tunes.org/tmp/phd/thesis.pdf), §§3.2.2–3.2.4.
All existentials here give witnesses.

| Property | Definition | Composition and sufficient assumptions |
| --- | --- | --- |
| Soundness | `Sound` requires a fully faithful concrete leg | `Fullness.sound-compose` for spans, `Compose.sound-compose` for the original representation |
| Completeness, all arrows | `Unrestricted` | `unrestricted-compose`, no extra assumptions |
| Completeness, safe arrows | `IsComplete` | `complete-compose`, compatible middle tests |
| Bounded liveness | `BoundedLive` | `bounded-compose`, matching middle test and lower `Cuts` |
| Observability | `IsObservable` | `observable-compose`, lower safe lifting, compatible middle tests and closure of bottom safety under composition |
| Totality | `Total` | `total-compose`, no extra assumptions |
| Advance preservation | `AdvancePreserving` | `advance-compose`, lower layer lifts the requested advance |
| Liveness | `IsLive` | `live-compose`, matching advancement and lower `Cuts` |
| Strong liveness | `IsStronglyLive` | `strong-compose`, lower output qualifies as an upper atomic step |

See [Implementation](Towers/Implementation.agda) and [the recovery argument](composition.md)
for the original proofs, [Climbing](Towers/Climbing.agda) for the finite results,
and [Runs](Towers/Runs.agda) for infinite runs. The order is always upper layer first.
The tests are parameters. For the bounded diagram use `atLeast` with each length
and threshold, or supply the corresponding predicates for real-valued lengths.
The proofs do not use additivity. A family of bounds composes pointwise by
choosing a lower output threshold that meets the upper input threshold.

## A missing midpoint

[Skipped](Towers/Skipped.agda) proves that matching lengths alone do not suffice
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

The renamed `ImmediateProgress.proof` requires the prefix followed by its suffix to
equal the input arrow. This changes the witness tuple for callers. It is a
one-advancing-arrow property, handled by `Compose.Legacy.live-compose`.

For advance preservation the lower layer may choose a different advance.
In `advance-fails` the upper layer can advance to 1, but the lower layer
can only jump to 2, outside the upper domain. Top ranks are 0, 1, 1 in
this example. A sufficient repair is `LiftsAdvance`, completeness restricted
to advancing arrows with advancing realizations. See `lifts-compose`.

## Infinite runs

A tree assigns evidence to cumulative arrows from the starting state.
It contains the identity, and each membership witness gives a next permitted
step and membership of the extended arrow. An infinite sequence gives such
a tree by recording positions. Conversely one may iterate the extension
witness from the root to select a sequence. For weak liveness include all
factorizations of prefixes. From an interior cut one can append the residual
and the next advancing step, using closure of advancement under precomposition.
Strong liveness keeps the actual positions and takes atomic steps as inputs.

The image tree stores a concrete witness for each middle prefix. Lower
liveness applied to the remaining tree supplies its next step. Upper
liveness selects a node, whose stored witness yields the composite hit.
Weak liveness uses `Cuts` to close the image under prefixes. Strong liveness
needs no such closure, but an arbitrary advancing block need not be atomic.

## Checking

Use the [pinned dependencies](composition.md#checking-the-proofs) with Agda 2.8.0.

```sh
agda Towers/Counterexample.agda
agda Towers/Runs.agda
agda Towers/Skipped.agda
```
