# Towers of Implementations in Cubical Category Theory

Towers formalizes implementations, their composition and the choices
preserved by comparisons in Agda. It builds on [Cubical with spans and comma categories](https://github.com/fare-patches/cubical/tree/spans).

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
[pinned Cubical revision](https://github.com/fare-patches/cubical/tree/ce507a768571710fbf382e5ffc3da6863a4bbb2d) in your Agda libraries file.
Cubical is the only dependency. From the repository root, run

```sh
make check
```

`make check` generates `Towers/Everything.agda` from the Agda files under
`Towers/` and typechecks it with warnings treated as errors. If Agda 2.8.0
is installed as `agda-2.8`, run `make check AGDA=agda-2.8`.

The full check includes examples, counterexamples and
[experiments](Towers/Experiments/Adjunction/README.md).
Import `Towers.Skew` for the core skew implementation theory.

[cubical]: 

## Implementations

An [implementation](Towers/Implementation.agda) of an abstract computation $A$
in a concrete computation $C$ is an arbitrary span $A \xleftarrow{\phi} O \xrightarrow{j} C$.
The first span goes from Home on the left to Away on the right.
By default, the abstract computation $A$ is Home and the concrete computation $C$ is Away.
In [View](Towers/Implementation.agda),
$\phi$ is `homeLeg`, $j$ is `awayLeg`, and $O$ is `W`, the computation of witnesses.
[Skew implementations](Towers/Skew/Base.agda) select realization and
observation safe points in a common history. This lets us stitch transitions
even when the intermediate safe point is of the other kind. For `aligned I`,
the history is exactly `I` and every witness serves both purposes.
Supply the history span and two maps into its witnesses, one for each
kind of safe point. The [four kinds of transition](#the-four-kinds-of-transition)
all come from that history, including their evidence.
Use `crossings I` to work with just the [two spans](Towers/Skew/Pair.agda).

When two layers switch at different safe points, the transition between
those points is **slack**. For example, the bytecode interpreter may
finish a store before the source debugger can read the result.
The store is the slack. The budget says whether we can afford it.

When the roles are fixed, `DirectionalView` calls $\phi$ `abstractLeg`
and $j$ `concreteLeg`. In `DirectionalSkewView`, `R` names realizations
and `O` observations. For instance, `R.concreteState r` is the concrete
state we start from and `O.concreteState o` the one we observe.

The observation witnesses at $c$ form the fiber of $j$ over $c$.
Fix a witness at each end of a concrete transition. Can we tell what it
did in the abstract computation? [Interpretability](Towers/Interpretability/Base.agda)
addresses this part of implementation soundness. A service can send a
receipt once or twice and end up in the same state. The recipient can
tell the difference. To capture that difference, the semantics must
distinguish the transitions and account for the sends.

| Aligned property | What it guarantees | Condition on the span |
| --- | --- | --- |
| WeakInterpretability | Some lift exists for the given endpoints | Fullness of $j$ |
| Interpretability | We can reconstruct the abstract transition | Fullness of $j$ and local injectivity |
| FaithfulInterpretability | We can also reconstruct the lift | Full faithfulness of $j$ |
| StrongInterpretability | We can also recover the witnesses at known safe points | Full embedding of $j$ |

[All four compose](Towers/Interpretability/Properties.agda).
Fullness alone guarantees a lift exists, but [two lifts may disagree](Towers/Counterexamples/Confusion.agda).
An [unused bit on a lift](Towers/Counterexamples/Confusion.agda)
can prevent faithfulness without changing the abstract answer.
Full faithfulness determines the lift but still allows an
[unused bit on a state](Towers/Examples/ObservationWitnesses.agda).
Strong interpretability determines the witnesses at safe points.
It does not require every concrete state to be a safe point.

For a [skew implementation](Towers/Skew/Interpretability.agda),
fix the realization of the input and the observation of the result.
Ordinary interpretability requires a transition between those witnesses
in the common history for every concrete transition. All such answers
must agree on the abstract transition.
Faithful interpretability also makes the evidence unique.
[Both compose](Towers/Skew/Coherence/Interpretation.agda)
and [recover their aligned definitions](Towers/Skew/Interpretability.agda).
Use [`Stack.stack U L up down`](Towers/Skew/Coherence/Composition.agda)
to restrict slack at the interface, or `composeSkew U L` to admit any slack.

### Choosing and remembering an explanation

A proof of mere existence hides the lift.
For an aligned span, [SplitFull](Towers/Structural.agda) supplies one.
For a skew excursion, a function returning an [Answer](Towers/Trips.agda)
supplies the abstract effect and its evidence. Choosing one answer leaves
other answers possible. Conversely, agreement on the effect lets us
[compute it](Towers/Interpretation.agda) without choosing the evidence.

**Can we stand by a choice?** Suppose two overlapping writes store 1 and 2
in a register. Both finish before anyone reads. Either order can explain
that prefix, but a subsequent read of 1 with no intervening write rules
out the order that left 2 in the register. Recording that order cannot
make it extendible. In [the common history](Towers/Skew/Base.agda),
arrows compose when their witness endpoints match. After an observation,
continuing may require an observation-to-observation arrow or a bridge
to a new realization.

[Herlihy and Wing (1990), §2.2](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf)
require some legal sequential explanation respecting real-time precedence.
[Golab, Higham and Woelfel (2011)](https://arxiv.org/abs/1103.4690)
require a prefix-preserving choice for strong linearizability.
These are comparisons. Towers would need to model the history constraints
explicitly. Its strong interpretability concerns recovery of witnesses.

**Why recover the witnesses?** Ordinary interpretability tells us what
the computation did, given the endpoint witnesses. A reflective computation
may use those witnesses and the transition witness as data when changing
the implementation at runtime. For instance, to migrate a running program,
we might consult a witness that records where the compiler put the live
variables of an inlined call.

Given the concrete transition and both endpoint witnesses,
`FaithfulInterpretability` lets us reconstruct the transition witness.
[StrongInterpretability](Towers/Skew/Interpretability/Strong.agda) also lets us
recover the endpoint witnesses at safe points. Neither property recovers
a past transition from a final snapshot or proves a migration correct.

We can therefore trade storage for reconstruction. Keeping the concrete
representation rich enough for reflection may cost time and space
throughout execution. When we reflect, reconstructing a witness may cost
more than reading a saved copy. Neither property bounds these costs.

What would we lose by discarding a witness we cannot reconstruct?

* An [unused bit](Towers/Examples/ObservationWitnesses.agda) gives us
  different witnesses for the same abstract answer.
* In [a debugger with a pending store](Towers/Examples/ObservationPolicies.agda),
  the same machine transition can give different abstract answers.
  Either fixed policy gives strong interpretability.
  If we allow either, we must remember which observation we made.

The two inclusions $O → W ← R$ are always fully faithful. With unique
endpoints, two points of the same kind naming the same witness must agree.
If the witnesses of $W$ form a set, both inclusions are therefore
[full embeddings](Towers/Skew/Interpretability/Strong.agda)
by `strong→includePointFullEmbedding`. This still allows a witness
to serve both purposes.

**[Strong interpretability composes](Towers/Skew/Coherence/Interpretation.agda).**
Aligned composition matches safe points directly. Skew composition records
a transition between them. To recover the whole witness we must therefore
recover that transition too, even when both layers happen to be aligned.

For skew implementations, strong interpretability includes
[UniqueSlack](Towers/Skew/Interpretability/UniqueSlack.agda).
From each concrete state there is at most one admissible way forward
to an observation and at most one admissible way back to a realization.
Each choice includes the safe point witness, transition and budget evidence.
Use the upper layer's tests at the interface. The stack inherits the
lower layer's tests. With identity slack, unique endpoint witnesses
already guarantee unique slack, so we recover the aligned definition.

Existence is independent. `TotalSlack` supplies both choices at every
state. It too composes. [Two identity layers](Towers/Counterexamples/SkewInterpretability.agda)
illustrate why allowing arbitrary slack can defeat uniqueness.

[WithSlack](Towers/Skew/Interpretability/WithSlack.agda) shows
when keeping the lower witness, slack and budget evidence suffices to
determine the upper witness.

## Reading the proofs

Start with [Implementation](Towers/Implementation.agda), then read the
[structural properties](Towers/Structural.agda).
[Trips](Towers/Trips.agda) gives the common rules for aligned and skew
implementations. SafePointReachability gets us to a return safe point.
Returnability also accounts for the whole transition away, including
the work needed to reach that safe point. The [omitted event](Towers/Counterexamples/Omission.agda)
shows why the first guarantee alone cannot supply the second.

For skew implementations, start with the common history in
[Skew.Base](Towers/Skew/Base.agda). The [imports in Towers.Skew](Towers/Skew.agda)
double as a reading guide, with prerequisites first.
Import `Towers.Skew` for the core theory or individual modules as needed.

Some aligned modules re-export their definitions and proofs together.
For example, `Towers.Realizability` re-exports
[weak and strong realizability](Towers/Realizability/Base.agda),
[realizability with a tested suffix](Towers/Observation/Base.agda) and
[their proofs](Towers/Realizability/Properties.agda).

The [annotated bibliography](towers.bib) connects the proofs to prior work
and points out where the hypotheses differ.

See [Naming in Towers](NAMING.md) for conventions and potential ambiguities
and [Writing in Towers](WRITING.md) for how to explain the formalization.

### The four kinds of transition

[Skew.Base](Towers/Skew/Base.agda) takes a history $A ← W → C$.
Tag each selected point by its role. A witness usable for both roles
gets a copy for each. Between any two tagged points, keep every arrow
of $W$ between their underlying witnesses. This gives $R → R$, $O → O$,
$R → O$ and $O → R$. [Stitching](Towers/Skew/Coherence/Stitching.agda)
checks the eight possible triples of roles when we stack layers.

For sets of points, each of the four collections of arrows is itself
a span of sets via source and target. Take the index category to have
two objects and exactly one arrow between each ordered pair.
[Niefield (2010)](https://tac.mta.ca/tac/volumes/24/12/24-12abs.html)
relates such lax diagrams of spans to categories over the index.
[Bénabou (2000), §7](https://ncatlab.org/nlab/files/Benabou-DistributorsAtWork.pdf#page=24)
uses distributors. [Niefield’s slides, p. 4](https://www-lmpa.univ-littoral.fr/CT08/slides/Niefield.pdf#page=4)
compare the two. In Towers we also keep both projections to $A$ and $C$,
and the types of points need not be sets.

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
