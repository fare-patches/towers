# Towers of Implementations in Cubical Category Theory

Towers formalizes implementations, their composition and the choices
preserved by comparisons in Agda. It builds on [Cubical with the span series][cubical].

## Checking the proofs

Use Agda 2.8.0. Register `cubical.agda-lib` from the
[pinned Cubical revision][cubical] in your Agda libraries file.
Cubical is the only dependency. From the repository root, run

```sh
make check
```

`make check` generates `Towers/Everything.agda` from the Agda files under
`Towers/` and typechecks it with warnings treated as errors. If Agda 2.8.0
is installed as `agda-2.8`, run `make check AGDA=agda-2.8`.

[cubical]: https://github.com/fare-patches/cubical/tree/cd2edd6d92eab909f2dec4d5804044cc41b405cd

## Implementations

[Naming conventions](NAMING.md) distinguish existence from chosen witnesses.

An [implementation](Towers/Implementation.agda) is an arbitrary span $A \xleftarrow{\phi} O \xrightarrow{j} C$.
The observation witnesses at $c$ form the fiber of $j$ over $c$.
[`isSound`](Towers/Soundness/Base.agda) means that $j$ presents a full subcategory
of $C$. It embeds observable states and is fully faithful on transitions.
A concrete state may be unobservable. In a sound implementation, its observation
witness is unique up to a path whenever one exists. See the [soundness proofs](Towers/Soundness/Properties.agda).

## Reading the proofs

Start with [Implementation](Towers/Implementation.agda), then read the
[structural properties](Towers/Structural.agda). The [naming table](NAMING.md#structural-properties)
relates them to the definitions in Cubical.
For topics split into submodules, import the parent module for both.
For example, `Towers.Completeness` re-exports
[the lifting conditions](Towers/Completeness/Base.agda) and
[their proofs](Towers/Completeness/Properties.agda).

## Composition laws

`U I⋆ L` stacks the upper implementation on the lower one by path pullback.
[`staggered U L`](Towers/Liveness/Staggered.agda) also records a middle
transition from the upper observation to the lower one. The links below
lead to the proofs. The identity column concerns `idImpl` in both cases.

| Property | Identity | Composition | Sufficient hypotheses |
| --- | --- | --- | --- |
| [Soundness](Towers/Soundness/Properties.agda) | `soundId` | `soundCompose` | Both layers sound |
| [Chosen totality](Towers/Structural.agda) | `splitTotalId` | `splitTotalCompose` | Both layers total with chosen witnesses |
| [Completeness](Towers/Completeness/Properties.agda) | `completeId` | `completeCompose` | Compatible middle simplicity tests |
| [Completeness for all transitions](Towers/Completeness/Properties.agda) | `completeAllId` | `completeAllCompose` | Both layers complete for all transitions |
| [Prefix completeness](Towers/Completeness/Properties.agda) | `prefixCompleteId` | `prefixCompleteCompose` | Upper observability, lower completeness and compatible middle tests |
| [Observability](Towers/Observation/Properties.agda) | `observableId` | `observableCompose` | Simple identities for the identity law. Lower lifting, compatible middle tests and composable suffix tests for composition |
| [Progress preservation](Towers/Progress/Properties.agda) | `progressId` | `progressCompose` | Lower layer lifts the requested progress transition |
| [Termination soundness](Towers/Progress/Properties.agda) | `terminationSoundId` | `terminationSoundCompose` | Shared middle progress criterion and lower `SplitFull` |
| [Strong liveness](Towers/Liveness/Properties.agda) | `stronglyLiveId` | `stronglyLiveCompose` | Exact matches and a shared middle progress criterion |
| [Liveness](Towers/Liveness/Properties.agda) | `liveId` | `liveCompose` | Staggered observations and a shared middle progress criterion |
| [Bounded liveness](Towers/Liveness/Bounds/Properties.agda) | `boundedLiveId` | `boundedLiveCompose` | Staggered observations and a shared middle threshold |
| [Uniform liveness](Towers/Liveness/Bounds/Properties.agda) | `uniformLiveId` | `uniformLiveCompose` | Staggered observations and matching middle thresholds |

A second [progress preservation theorem](Towers/Progress/Properties.agda),
`progressPreservingCompose`, lets the lower layer choose another progressing
transition between upper-observable states. The upper layer must lift that
transition between the given representatives and reflect its progress.
[Skipped](Towers/Counterexamples/Skipped.agda) and
[BranchChoice](Towers/Counterexamples/BranchChoice.agda) isolate the
endpoint and transition requirements.

## Which choices must a comparison preserve?

The five examples in [Towers.Examples.Categories](Towers/Examples/Categories.agda)
illustrate how to combine properties. Use `_×ᴰ_` to pair decorations,
including application-specific data such as debugging information, once
you specify how to supply it for identities and combine it under composition.

| Construction | What a comparison preserves |
| --- | --- |
| [PreservingTotalLocallyTotalBicategory](Towers/Examples/Categories.agda) | The chosen representative of each state and the chosen lift at every pair of observable endpoints |
| [PreservingLocallyTotalBicategory](Towers/Examples/Categories.agda) | Chosen transition lifts at all observable endpoints |

Both constructions allow lifts that need not respect composition.
Each ordinary category identifies implementations up to comparisons
invertible **with those preservation requirements**. State spaces may
have higher paths. Transition categories may have equations.

Undecorated implementations use the library's `Spans` and `SpanCategory`
directly. The [Towers.Category](Towers/Category.agda) `Forgetful`
construction allows every span map, even when the implementation carries
choices. In `TotalLocallyTotalCategory` changing those choices
alone always gives the same morphism, as `Forgetful.forgetWitnesses` proves.

The [thesis notes](https://github.com/fare-patches/reconciling/blob/standalone-build/TOWERS.md)
map the chapter and the Climbing diagrams to the Agda development.

## Papers and Talks by Francois-Rene Rideau on the topic

### Papers

[Reconciling Semantics and Reflection — Formalisms, Protocols, Applications and Architecture](http://fare.tunes.org/tmp/phd/thesis.pdf),
unfinished PhD thesis (started 1998, largely rewritten circa 2016).

[“Climbing Up the Semantic Tower — at Runtime”](https://github.com/fare/climbing),
a 2-page paper ([PDF](http://fare.tunes.org/files/climbing/climbing.pdf))
presented at the
[Off the Beaten Track (OBT)](https://conf.researchr.org/track/POPL-2018/OBT-2018)
workshop at [POPL 2018](https://popl18.sigplan.org/home).

[Reflection with First-Class Implementations](https://github.com/fare/fci2017),
a paper ([PDF](http://fare.tunes.org/files/fci2017/fci.pdf),
[HTML](http://fare.tunes.org/files/fci2017/fci.html))
I submitted at [SNAPL 2017](http://snapl.org/2017/cfp.html),
but was rejected for being too abstract without implementation or examples.

### Talks

“First-class Implementations” talks at
[BostonHaskell in 2016](https://youtu.be/heU8NyX5Hus)
([slides](http://fare.tunes.org/files/cs/fci-bh2016.pdf)),
[Lisp NYC in 2017](https://www.meetup.com/LispNYC/events/237759785/)
([slides](http://fare.tunes.org/files/cs/fci-ln2017.pdf) (no surviving archived video?),
and at [LambdaConf 2018](https://youtu.be/fH51qhI3hq0)
([slides](http://fare.tunes.org/files/cs/fci-lc2018.pdf)).
