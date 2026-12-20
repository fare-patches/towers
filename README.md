# Towers of Implementations in Cubical Category Theory

Towers formalizes implementations, their composition and the choices
preserved by comparisons in Agda. It builds on [Cubical with spans and comma categories](https://github.com/fare-patches/cubical/tree/spans).

## Checking the proofs

Use Agda 2.8.0. Register `cubical.agda-lib` from the
[pinned Cubical revision](https://github.com/fare-patches/cubical/tree/6e060dc0af1a7357a760f9117f2c9bd4f8dc58ef) in your Agda libraries file.
Cubical is the only dependency. From the repository root, run

```sh
make check
```

`make check` generates `Towers/Everything.agda` from the Agda files under
`Towers/` and typechecks it with warnings treated as errors. If Agda 2.8.0
is installed as `agda-2.8`, run `make check AGDA=agda-2.8`.

The full check includes examples and counterexamples. Import
`Towers.Skew` to use the skew implementation theory without loading either.

[cubical]: 

## Implementations

An [implementation](Towers/Implementation.agda) of an abstract computation $A$
in a concrete computation $C$ is an arbitrary span $A \xleftarrow{\phi} O \xrightarrow{j} C$.
The first span goes from Home on the left to Away on the right.
By default, the abstract computation $A$ is Home and the concrete computation $C$ is Away.
In [View](Towers/Implementation.agda),
$\phi$ is `homeLeg`, $j$ is `awayLeg`, and $O$ is `W`, the computation of witnesses.
[Skew implementations](Towers/Skew/Base.agda) supply a separate span for
the return. Both crossings use the departure's choice of Home.

When the roles are fixed, `DirectionalView` calls $\phi$ `abstractLeg`
and $j$ `concreteLeg`. In `DirectionalSkewView`, `R` names realizations
and `O` observations. For instance, `R.concreteState r` is the concrete
state we start from and `O.concreteState o` the one we observe.

The observation witnesses at $c$ form the fiber of $j$ over $c$.
[Soundness](Towers/Soundness/Base.agda) means that $j$ is fully faithful.
Fix a witness at each end of a concrete transition. Exactly one transition
in $O$ must account for it. The witnesses themselves may carry an
[unused bit](Towers/Examples/ObservationWitnesses.agda).
A full embedding additionally makes the witness unique whenever it exists.
[Both properties compose](Towers/Soundness/Properties.agda).

[Skew soundness](Towers/Skew/Soundness.agda) fixes a realization of the
input and an observation of the result. Every concrete transition in
between must have a unique witnessed abstract interpretation under the
specified correspondence. This composes across layers and recovers
aligned soundness for the shared span's own correspondence.

## Reading the proofs

Start with [Implementation](Towers/Implementation.agda), then read the
[structural properties](Towers/Structural.agda).
For topics split into submodules, import the parent module for both.
For example, `Towers.Realizability` re-exports
[weak and strong realizability](Towers/Realizability/Base.agda),
[realizability with a tested suffix](Towers/Observation/Base.agda) and
[their proofs](Towers/Realizability/Properties.agda).

The [annotated bibliography](towers.bib) connects the proofs to prior work
and points out where the hypotheses differ.

See [Naming in Towers](NAMING.md) for conventions and potential ambiguities
and [Writing in Towers](WRITING.md) for how to explain the formalization.

## Papers and talks by François-René Rideau

### Papers

[Creators, Turtles and Puppeteers: Three Axes of Runtime Reflection for Simpler, Safer Computing](https://arxiv.org/abs/2612.24412),
December 2026. The paper explains how observability and composition support
migration between implementations.

[Reconciling Semantics and Reflection — Formalisms, Protocols, Applications and Architecture](http://fare.tunes.org/tmp/phd/thesis.pdf),
unfinished PhD thesis (started 1998, largely rewritten circa 2016).

[“Climbing Up the Semantic Tower — at Runtime”](https://github.com/fare/climbing),
a 2-page paper ([PDF](http://fare.tunes.org/files/climbing/climbing.pdf))
presented at the
[Off the Beaten Track (OBT)](https://conf.researchr.org/track/POPL-2018/OBT-2018)
workshop at [POPL 2018](https://popl18.sigplan.org/home).

[Reflection with First-Class Implementations](https://github.com/fare/fci2017),
unpublished manuscript, 2017 ([PDF](http://fare.tunes.org/files/fci2017/fci.pdf),
[HTML](http://fare.tunes.org/files/fci2017/fci.html)).

### Talks

“First-class Implementations” talks at
[BostonHaskell in 2016](https://youtu.be/heU8NyX5Hus)
([slides](http://fare.tunes.org/files/cs/fci-bh2016.pdf)),
[Lisp NYC in 2017](https://www.meetup.com/LispNYC/events/237759785/)
([slides](http://fare.tunes.org/files/cs/fci-ln2017.pdf) (no surviving archived video?)),
and at [LambdaConf 2018](https://youtu.be/fH51qhI3hq0)
([slides](http://fare.tunes.org/files/cs/fci-lc2018.pdf)).
