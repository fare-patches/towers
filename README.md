# Towers of Implementations in Cubical Category Theory

Towers formalizes implementations and their composition in Agda.
It builds on [Cubical with spans and comma categories](https://github.com/fare-patches/cubical/tree/spans).

## AI Warning

This repository was developed with the help of GPT 6.3 Astra,
with additional reviews by Claude Opus 5.5 then 5.6.
I had fully reviewed an earlier simpler version of the repository
(v1, 0e4d7bd6d43c0951881932f6cced9ae26dd97f8c).
Since then, I have used my clankers to massively rewrite the repository
to include "skew" implementations that generalize the previous "straight" ones.
After a couple days of chaotic initial developments in search of the right definitions,
I have spent a lot of time refactoring and cleaning up the sloppy mess into
a nicely factored set of constructions I am proud of,
with enlightening names and explanations that carry computational meaning,
while pruning what doesn't match that standard.
However, it takes hours for this meatbag to make sense of what the clankers do and check in minutes,
and figure out how to explain to the clankers what I should have been asking right at the start.
I have reviewed the core of the formalization. Some files have changed since then.
See the [review checklist](review-checklist.md) for the status of each file.

I welcome feedback and improvements,
and will gladly fix any issue that bothers you with this development.

## Overview

### Computations and their Implementations

A computation $C$ is a category whose objects are the states of the computation
and whose morphisms are the valid transitions between those states.

An implementation is a correspondence between an abstract computation $A$
and a concrete computation $C$ that preserves the structure of those states and transitions.
But what kind of correspondence?

### Straight Implementations and Skew Implementations

I start with a simple notion of straight [implementation](Towers/Straight/Base.agda)
where safe points in $C$ reversibly yield a synchronous interpretation of its structure
into that of $A$. Straight implementations offer a sequential ("single-threaded") model
that is great to reason about simple compilers and interpreters. But when composing
implementations, safe points of one layer must align with those of the next
for the interpretation to still be recoverable. This requirement only works
if there's a single author or team of coordinated authors across all layers.

I then introduce a notion of [skew implementation](Towers/Skew.agda)
that lifts limits of the previous notion when composing implementations:
instead of requiring aligned “safe points”, skew implementations support
arbitrary “crossing points”, where each crossing may carry forward slack.
An interpretation can then be extracted from the composition of
Implementations developed by independent teams without coordination.
The tradeoff is that the correspondence between the computations is not synchronous,
and so in exchange for being able to adequately reason about the implementation
of concurrent programs, the reflective API for manipulating programs is both
weaker and more complex.

### Properties of Implementations

Together with implementations and their interpretation,
I study various properties that one may require from their implementations
to ensure their correctness, usability and adequacy for various tasks.
Also included are several examples, counter-examples (to obviously conjectured non-theorems),
and even a few half-baked experiments that I haven't yet bothered to clear up.

Many interesting properties of implementations are asymmetrical:
in soundness properties like [Interpretability](Towers/Straight/Interpretability.agda),
it is very important to distinguish
which is the abstract computation that provides a specification,
and which is the concrete one that must fulfill it.

But many other interesting properties of implementations are symmetrical:
you can exchange the roles of the abstract and concrete implementations,
and you exchange realizability and observability.
For these, I developed a vocabulary in terms of home computation, away computation,
trips that are goings from home to away and comings from away to home,
excursions into the away computation, and roundtrips that come back after an excursion.

### Liveness in a tower

[Liveness](Towers/Liveness/Base.agda) promises one abstract accomplishment
per departure if the concrete computation keeps making progress.
In a straight implementation, every bridge state is a possible departure.
In a skew implementation, the resulting bridge state need not be a realization
point from which we can ask for progress again.

Suppose a hundred intermediate instructions suffice for one abstract instruction.
If the lower layer eventually accomplishes those hundred instructions,
the stack eventually accomplishes the abstract instruction, however long it takes.
This is [`stackBoundedOverLive`](Towers/Skew/Liveness.agda).
If the upper layer supplies a bound for each abstract goal and the lower layer
eventually meets each requested bound, `stackUniformOverLive` gives liveness
for each abstract goal separately.

Without an upper bound, `stackLiveness` asks the lower layer for liveness
at every bridge state reachable from a realization point.
It gives the stack liveness from its realization points.
We can use that result directly as the upper premise of `stackLiveness`
or the lower premise of `stackBoundedOverLive`. To use it as the lower
premise of `stackLiveness`, we still have to establish liveness at reachable states.

### Witnesses and Metaprogramming

These theories and proofs are developed in Cubical Agda, a system that leverages the
*univalence* of Homotopy Type Theory, a style of logic systems that does not casually
discard the proofs of theorems as irrelevant, and especially not proofs of equivalences.

There is a very *practical* reason why univalence matters:
your equivalence proofs are no longer just certificates to hang on a wall, but
tools to consistently transform entire programs, data structures and with them
the proofs of their properties, that in turn are tools!

Implementations developed and proven correct in this style could then have
the proofs of their correctness used to automatically derive the code to
realize (compile) abstract programs or observe concrete programs, and from them
migrate them to different implementations, etc. [Rideau2026Creators]

## Reading the proofs

Frankly, ask your friendly neighborhood clanker to read the source for you
then guide you through it. It's not very long for them.

The [annotated bibliography](towers.bib) connects the proofs to prior work
and points out where the hypotheses differ.

See [Naming in Towers](NAMING.md) for conventions and potential ambiguities
and [Writing in Towers](WRITING.md) for how I'm trying to (get my clanker to) explain it all.

## Papers and talks by François-René Rideau

### Papers

[Rideau2026Creators] [Creators, Turtles and Puppeteers: Three Axes of Runtime Reflection for Simpler, Safer Computing](https://arxiv.org/abs/2612.24412),
December 2026. The paper explains how observability and composition support
migration between implementations.

[Rideau2018Reconciling] [Reconciling Semantics and Reflection — Formalisms, Protocols, Applications and Architecture](http://fare.tunes.org/tmp/phd/thesis.pdf),
unfinished PhD thesis (started 1998, largely rewritten circa 2016).

[Rideau2018Climbing] [“Climbing Up the Semantic Tower — at Runtime”](https://github.com/fare/climbing),
a 2-page paper ([PDF](http://fare.tunes.org/files/climbing/climbing.pdf))
presented at the
[Off the Beaten Track (OBT)](https://conf.researchr.org/track/POPL-2018/OBT-2018)
workshop at [POPL 2018](https://popl18.sigplan.org/home).

[Rideau2017FCI] [Reflection with First-Class Implementations](https://github.com/fare/fci2017),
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

## Checking the proofs

### From a fresh checkout

If you lack a checkout or Git cannot clone the repository, see the
[archive fallback and setup details](INSTALL.md).

On x86-64 Linux, run this from the repository root with Bash, curl,
GNU tar, xz, gzip, GNU coreutils, find, sed, cmp and make available.

```sh
./check-pinned.sh
```

The [script](check-pinned.sh) downloads the Agda 2.8.0 Linux binary and
the pinned Cubical sources, checks both archives against SHA-256 digests,
and runs `make check` with a temporary library registry. It caches the
compiler and Cubical under the ignored `env/` directory. Subsequent runs
can use the cache offline. No root access or edits to `~/.agda` are needed.

On ARM Linux, or to use an existing compiler, supply the executable name
or path. The script checks its version and still sets up Cubical.

```sh
AGDA=agda-2.8 ./check-pinned.sh
```

### With an existing Agda library registry

Use Agda 2.8.0. Register `cubical.agda-lib` from the
[pinned Cubical revision](https://github.com/fare-patches/cubical/tree/70b59ad27b096d40e5b2d1b29c06798d790ecf69) in your Agda libraries file.
Cubical is the only dependency. From the repository root, run

```sh
make check
```

`make check` generates `Towers/Everything.agda` from the Agda files under
`Towers/` and typechecks it with warnings treated as errors. If Agda 2.8.0
is installed as `agda-2.8`, run `make check AGDA=agda-2.8`.
