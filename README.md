# Towers of Implementations in Cubical Category Theory

This library describes Towers of Implementations, as first formalized
in [Francois-Rene Rideau's PhD thesis][1], on top of
the [cubical][2] and [cubical-categorical-logic][3] libraries.

[1]: https://fare.tunes.org/tmp/phd/thesis.pdf
[2]: https://github.com/agda/cubical
[3]: https://github.com/fare-patches/cubical-categorical-logic/tree/6fb2e21b1c25d3ea21a3d45a05e56f3d456134cd

This branch uses the [pinned dependency revisions](composition.md#checking-the-proofs). [Towers/Spans.agda](Towers/Spans.agda) compares the specialized implementation composite with the general span of functors.

[Towers/Category.agda](Towers/Category.agda) constructs the wild bicategory of implementations and its ordinary category modulo invertible comparisons. Both admit [composable properties](thesis.md#adding-properties), including totality and cofullness together.

[Towers/Split.agda](Towers/Split.agda) gives the variant where comparisons
[preserve chosen lifts](thesis.md#preserving-chosen-lifts).

[Thesis correspondence](thesis.md) tracks the definitions, identity and composition proofs, and corrections by subsection.

[Which properties survive composition?](climbing.md) maps the Climbing paper and slides to the Agda proofs and counterexamples.

[When observability composes](composition.md) documents the Agda records, the two composition lemmas, and a finite counterexample.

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
