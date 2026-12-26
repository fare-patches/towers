# Towers of Implementations in Cubical Category Theory

_Towers_ formalizes a theory of implementations and their composition in Cubical Agda.

An implementation relates an “abstract” computation to a “concrete” one.
Many logical properties of this relation may be used to ensure that
the concrete one can indeed be used to compute answers and behaviors
“as if” the abstract one had been computing “directly”.

Compared to previous approaches, my skew implementations:

  - Use two separate interfaces to cross from one computation to the other and back,
    kept coherent by being part of a common bridge exploiting a lot of symmetries.
  - Compose by recording a common future of the intermediate computation,
    without requiring either layer to be ahead of the other,
    and therefore *do not require synchronized observation points* where the semantics match.
  - Demonstrate how these properties can also be viewed as a runtime protocol
    to actually compute with these implementations, using univalence.

_CliffsNotes_: To compose A ← B₁ → M and M ← B₂ → C, Clanky tells me the magic trick was
  to use the comma category (B₁ × B₂) ↓ Δ_M as the new bridge
  (up to equivalence, and to a common torture of notation).
  You're welcome. (No, I can't speak Category Theory black speech, either.)

_AI Disclosure_: As of v2, GPT 6.3 Astra wrote almost all this code, in close interaction with me,
  with additional reviews by Claude Opus 5.5 then 5.6.
  I have extensively reviewed the core code and relentlessly had the AI
  simplify and refactor it to my specifications.
  See [Making of](#making-of).

## Overview

### Computations and their Implementations

A computation $C$ is a category whose objects are the states of the computation
and whose morphisms are the valid transitions between those states.

An implementation is a correspondence between an abstract computation $A$
and a concrete computation $C$ that preserves the structure of those states and transitions.
But what kind of correspondence?

I model an implementation as a span of functors.
In other words, there is a computation which I call the *bridge*,
and two functors from that bridge,
one up to the abstract computation, the other one down to the concrete computation.
(A functor is a total mapping from state to state and transition to transition
that preserves the composition structure of transitions, including identity transitions.)

The approach generalizes previous formalisms such as
[the simulation diagrams of CompCert](Towers/Appendix/CompCert.agda),
[(bi)simulation between labelled transition systems](Towers/Appendix/Simulation.agda),
and [refinement mappings for finite runs](Towers/Appendix/Refinement.agda).

### Straight Implementations and Skew Implementations

I start with a simple notion of [straight implementation](Towers/Straight/Base.agda) where
safe points in $C$ yield a synchronous interpretation of its structure into that of $A$.
Straight implementations are great for reasoning about simple compilers and interpreters,
especially on sequential processors.
Straight implementations compose by regular span composition.
Composite safe points are then those safe points of the upper layer
that coincide with safe points of the lower layer.
Interpretability is preserved by composition—but what good is that
if you may never reach another composite safe point
(as with [odd and even ticks](Towers/Examples/Liveness.agda))?
Aligning those safe points might require a single author, or
a team of coordinated authors across all layers.

I then introduce a notion of [skew implementation](Towers/Skew/Base.agda)
that lifts the limits of the previous notion when composing implementations,
by allowing *slack* between “crossing points” (that need only allow crossing in one direction)
rather than requiring alignment of “safe points”
(that allow crossing in either direction without advancing either computation).
Composite bridges record forward transitions from each layer's view
of the intermediate computation to a common future
(in categorical terms, they are pullbacks of comma categories (gesundheit)).
Slack accounts for delays in realization and observation,
relating the layers’ views of the intermediate computation
by their common possible futures rather than a common present.
Implementations can thus be composed without coordination on safe points,
their semantic correspondence asynchronous rather than synchronous.
In exchange for accommodating unsynchronized computations (and especially concurrent ones),
the corresponding reflective API is both weaker and more complex.

### Properties of Implementations

You will require specific properties of your implementation
to address each of the following concerns:

  - *What does it mean?*
    Your main soundness property will be a variant of **Interpretability**
    ([straight](Towers/Straight/Interpretability.agda) or [skew](Towers/Skew/Interpretability.agda)),
    so every concrete transition from a realization point to an observation point
    admits an abstract interpretation.
    This is the property that allows you to claim that the relation between the two computations
    is an implementation of the abstract one by the concrete one,
    rather than the opposite (though it could be both), or something altogether different.

  - *How do I start or resume it?*
    You will need one or more variants of **Realizability**
    ([straight](Towers/Straight/Realizability.agda) or [skew](Towers/Skew/Base.agda)),
    so you may *realize* (“implement”),
    modulo some *slack* (simple enough forward computation),
    any abstract transition of interest
    (typically, simple transitions from all the *states*
    that fit into your physical computer's memory),
    so as to reach some concrete state that you can then compute from.
    You may require only [RealizationReachability](Towers/Skew/Base.agda)
    if you can start a fresh concrete computation every time,
    rather than continue an existing one.

  - *How do I get results?*
    You will need some variant of **Observability**
    ([straight](Towers/Straight/Observability.agda) or [skew](Towers/Skew/Base.agda)),
    so you may *observe*, always modulo some *slack*,
    any concrete transition of interest (typically, *all* the transitions from realized states
    that you can run with the time and memory you have)
    into an abstract transition that you can then *interpret* as its meaning and/or result.
    While Interpretability guarantees an abstract meaning for whichever roundtrip
    you make through the concrete computation, Observability helps you
    complete such a roundtrip from wherever you may interrupt the concrete computation.

  - *Will it get anything done?*
    You will probably want some variant of **Liveness**
    ([straight](Towers/Straight/Liveness.agda) or [skew](Towers/Skew/Liveness.agda))
    so you are guaranteed some form of *progress*
    from concrete computations that run long enough (in vanilla Liveness, indefinitely).
    Here the progress that matters is expressed in terms of abstract transitions realized
    by the series of concrete transitions;
    but the concrete computation may already have run further ahead
    by the time you experience the abstract progress it has implemented.
    You may also want [HaltedSoundness](Towers/Liveness/Progress.agda)
    to ensure that whenever you observe a halted concrete computation,
    the abstract computation has halted too.


### Symmetries and Asymmetries

To understand the theory of implementations,
it helps to be aware of one symmetry and two asymmetries:
a symmetry by which *you can exchange abstract and concrete* in some (not all) definitions,
and two asymmetries that *meaning always goes up* while *time always moves forward*.

The main symmetry is that between the definitions of realizability and observability.
If you exchange “abstract” and “concrete”, one becomes the other:
both are special cases of a common concept of [Returnability](Towers/Return.agda).
To exploit the symmetry, I introduce a vocabulary in terms of [Journey](Towers/Journey.agda),
with a home computation, an away computation, a trip that crosses to the other side,
a [return](Towers/Return.agda) back home, and a roundtrip
with corresponding away and home transitions.
Now, the general definitions are symmetrical, but the use cases are not:
returnability is used with different parameters when going down with realizability
than when coming back up with observability.

The fact that *meaning always goes up* in practice means that you really want *all*
your concrete transitions to somehow indirectly correspond
to some abstract transition you can observe—or else the concrete transition *goes wrong*:
it wanders into la-la land, or worse, yields incorrect results, has harmful side-effects,
or lets an Enemy control your machine.
In categorical terms, the functor from the bridge down to the concrete computation is *full*
(at least from realization points to observation points)—and
it is even better if it is also faithful, or at least locally left-unique,
i.e. there is only one clear interpretation to any concrete computation that you observe
given the initial and final crossing points.

The fact that *time always moves forward* means that there is no computational meaning
to ever trying to go back in time. And in the skew case, time moves forward even as you
try to observe or realize computations, so you can't even rely on stopping time.
To cope with ever-present time lag, a very important concept throughout
is that of *slack* (B.ob→D.obᵇₛ approves!).
Slack is made of transitions that take you forward from the state
you want to realize (if abstract) or observe (if concrete) to a state where you can cross.
Those transitions must satisfy a criterion of being “simple” enough:
typically, no externally visible I/O, and a short time limit
(say a hundred microseconds, after you add up all slack at all layers).

In the “straight” case, you allow no *concrete* slack when realizing
and no *abstract* slack when observing, so that your safe points allow crossing both ways,
providing synchronized semantics between your computations.
By contrast, in the more general case of skew implementations,
you embrace slack in all situations—*Always Be Computing, Definitely Ever Forward*.
The advantage of skew implementations is that they work well even when implementation layers
remain slightly out of sync—which is particularly important for concurrent computations,
but also just in the common situation that there are no aligned safe points across layers.

Symmetries and asymmetries can be exploited to make proofs and disproofs easier.
Proofs easier: you can exchange abstract and concrete and have two properties for the price of one.
And the two properties often cancel out or complement each other to a point,
yielding useful results. Also, you don't have to align things exactly, slack is allowed.
Disproofs easier: oh, your definition or conjecture depended on meaning flowing down,
or time going backward? Then it can immediately be rejected as false
or computationally meaningless even if consistent.

### Mutual implementations

An emulator that always runs two threads in the same legal order might be
perfectly adequate for running my program. For finding race conditions,
I want it to be able to reproduce *every* possible outcome,
especially the ones I didn't think of!

Fix the public starts and finishes and what we observe of a run.
Two computations are **behaviorally equivalent** if, between each such pair
of endpoints, each admits all and only the observable behaviors of the other.
We can prove this by [mutual implementation](Towers/Appendix/MutualImplementation.agda)
on one bridge that preserves observable effects. WeakInterpretability in both
directions suffices. With ordinary Interpretability in both directions,
the translations of runs are even inverse to each other.

The machines can still look quite different inside.
[Two steps can implement three and vice versa](Towers/Examples/Endpoints.agda)
if we count completed operations. The same bridge fails
[bisimulation](Towers/Appendix/Simulation.agda) at the first intermediate step.
Whether a run ever finishes is a separate question.

### Witnesses and Metaprogramming

These theories and proofs are developed in Cubical Agda, a system that does not
casually discard the proofs of theorems as irrelevant. And thanks to univalence,
proofs of equivalence are not just certificates to hang on a wall, but
tools to consistently transform entire programs and data structures,
and with them the proofs of their properties, which in turn are tools!
You don't have to painfully transport those structures by hand
as you would (and could) without univalence.

Implementations developed and proven correct in this style could then have
the proofs of their correctness used to automatically derive the code to
realize (compile) abstract programs or observe concrete programs, and
migrate these running programs to different implementations, etc. [Rideau2026Creators]

## Reading the proofs

Frankly, ask your friendly neighborhood clanker to read the source for you
then guide you through it. It's not very long for them.

You might also be enlightened by the [examples](Towers/Examples.agda),
including counter-examples to plausible conjectures.
There is an [appendix](Towers/Appendix.agda) with further interesting results
not essential to the core theory.
But I didn't review the examples and appendix as closely as the core theory.

The [annotated bibliography](towers.bib) connects the proofs to prior work
and points out where the hypotheses differ.
[Look up a citation key](BIBLIOGRAPHY.md) to find the related definitions,
proofs and examples.

See [Naming in Towers](NAMING.md) for conventions and potential ambiguities.

Contributors squishy and clanky, please further read the guide to [Writing in Towers](WRITING.md).

## Making of

Modulo minor bugs, I had the essentials of the theory of (straight) implementations in 1999,
their basic categorical variant in 2016, and an initial minimal formalization in 2019.
But their much improved categorical formalization and the generalization to skew implementations
were crucially made possible by AI technology in 2026, thanks to its ability
to rapidly conduct experiments and refactor code, and to search and digest extant literature.

Clankers explore new ideas at blazing speed, with Agda keeping them consistent;
experiments that would have taken days by hand now take minutes.
If anything, what limits development speed is that it takes hours for this meatbag
to make sense of what the clankers do and check in minutes,
and figure out how to explain to them what I should have been asking right at the start.
Ah, clankers will also misunderstand requirements, take shortcuts, insert their prejudice,
and generate a lot of redundant nonsense—but with some persistence,
I could eventually have them satisfy my desires and my sense of aesthetics.

After a couple of days of chaotic initial developments in search of the right definitions,
it still took me many days and nights to refactor the theory and clean up the sloppy mess into
a nicely factored set of constructions that satisfy me—there again with massive help
from my AI assistants. It just takes time to identify computationally meaningful definitions,
to name them with a coherent lexicon that guides the intuition rather than misleads it,
and to organize them around enlightening explanations, all while
aggressively pruning content that doesn't match that standard or isn't relevant or important enough.

And so nearly all the code in this repository was written by AI.
I have fully reviewed the core development files as of v2,
but I have so far let my clankers loose on the Appendix and Examples,
and have not as closely reviewed those parts of the repository.

In the end, I am proud of the structure of the theory, its core constructions and their presentation.
Even then, my attention is limited, and I may have overlooked problems
in some of the less important definitions and theorems. I welcome feedback and improvements,
and will gladly fix any issue that bothers you with this development.
I leave you to judge whether I did a decent job—and invite you to help me improve it.

## Papers and talks by François-René Rideau

### Papers

[Rideau2026Creators] [Creators, Turtles and Puppeteers: Three Axes of Runtime Reflection for Simpler, Safer Computing](https://arxiv.org/abs/2612.24412),
December 2026. The paper explains how observability and composition support
migration between implementations.

[Rideau2018Reconciling] [Reconciling Semantics and Reflection — Formalisms, Protocols, Applications and Architecture](http://fare.tunes.org/tmp/phd/thesis.pdf),
unfinished PhD thesis (started 1998, largely rewritten circa 2016).

[Rideau2018] [“Climbing Up the Semantic Tower — at Runtime”](https://github.com/fare/climbing),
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
([slides](http://fare.tunes.org/files/cs/fci-ln2017.pdf) (no archived video)),
and at [LambdaConf 2018](https://youtu.be/fH51qhI3hq0)
([slides](http://fare.tunes.org/files/cs/fci-lc2018.pdf)).

## Checking the proofs

This theory builds on [Cubical, with spans and comma categories](https://github.com/fare-patches/cubical/tree/spans).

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
[pinned Cubical revision](https://github.com/fare-patches/cubical/tree/9cc3d411429fbdc128a0b9106e677f97bbcb07ae) in your Agda libraries file.
Cubical is the only dependency. From the repository root, run

```sh
make check
```

`make check` generates `Towers/Everything.agda` from the Agda files under
`Towers/` and typechecks it with warnings treated as errors. If Agda 2.8.0
is installed as `agda-2.8`, run `make check AGDA=agda-2.8`.
