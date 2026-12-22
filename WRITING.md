# Writing in Towers

**Spend clanker tokens to spare squishy tokens.**

Write for a computer scientist who understands computation and may never
have studied category theory. One such reader is the author returning
six months later. Even a reader who understood the previous file yesterday
may have forgotten which way a particular span goes.

## Give the reader a reason to open the file

Start an Agda file with a short header. Give the reader enough to
decide whether to keep reading.

1. **Description.** What computational problem does this file address?
2. **Payoff.** What can we now do, and under what conditions?
3. **Example.** Show where the difficulty arises. Leave out details that
   play no part in the solution.
4. **Theorems.** State the guarantees and the hypotheses they need.
   Flag any stronger conclusion a reader might reasonably expect.
5. **Literature.** Where helpful, relate the construction to prior work.
   This is a good place to introduce the categorical terminology.

See how [Test](Towers/Test.agda) explains why two short transitions
may take too long together, and how [Return](Towers/Return.agda)
distinguishes the work requested from the extra work needed to stop.

Name public operations for what they do in a computation.
Give the categorical name in a comment beside the construction.
Introduce the general abstraction into the proof when it makes the proof easier to
follow or lets several results share an argument.

Cite relevant prior work by key from [towers.bib](towers.bib).
Keep the explanation of a construction where it is defined.

## Explain the choices in a theorem

Say what the caller supplies, what the implementation gets to choose,
and what must hold for every choice.
A change in who chooses can be the whole point of a theorem.

For example, suppose two stack frames represent the same abstract state.
Can we resume in *some* suitable frame? Can we resume in *whichever*
frame the caller specifies? Keeping the current frame may solve the
first problem even when we cannot move it to the other address.

Name the hypothesis that makes the conclusion possible. If dropping it
breaks the result, say what goes wrong and link the counterexample.
Distinguish what the proof needs from what we know to be necessary.
For a special case, say what useful situation it excludes.

## Give the same concept the same name

Use the module qualifier to distinguish [simple interpretability](Towers/Interpretability/Base.agda)
from [skew interpretability](Towers/Skew/Interpretability.agda).
In both cases a transition of the bridge `B` tells us what happened
at each level. The difference is which endpoints we consider.

* In a simple implementation, we may start and stop at any bridge state.
* In a [skew implementation](Towers/Skew/Base.agda), we start a concrete
  run at a realization point and report its result at an observation point.
  The run may pass through states where we can do neither.

Only the [independent journeys experiment](Towers/Experiments/Independent/Pair.agda)
needs a separate rule relating transitions on the two sides.

Use *transition* for what a computation does. When explaining an
*effect*, say what a user could observe. Two transitions can leave the
machine in the same state even though only one emitted a byte.

## Make the most of the symmetry of spans

Use [Journey](Towers/Journey.agda) and the names Home and Away when
the same definition or proof works in both directions. Home is where
we start and return. Away is where we do the requested work.

| Home | Away | Leave by | Return by |
| --- | --- | --- | --- |
| Abstract | Concrete | Realization | Observation |
| Concrete | Abstract | Observation | Realization |

For example, a debugger can run machine code and return to the
source program, or run a source statement in an interpreter and
resume the machine. State which side is Home before explaining a trip.

In [Crossability](Towers/Crossability.agda), a `Crossing` accounts for
the requested transition itself. A `Trip` also allows a continuation.
In [Return](Towers/Return.agda), the caller supplies the departure point
and the transition away. We choose a return point and a continuation
that passes the test. The bridge must account for the whole trip.

Use `converseSpan` to exchange the roles of a simple implementation.
For a pair of independent journeys,
[`reverseSkew`](Towers/Experiments/Independent/Pair.agda)
also exchanges observation and realization points. Time still runs
forward. Check which hypotheses hold in the new direction.

Use Abstract and Concrete when the distinction matters. For example,
[strong step realizability](Towers/Realizability.agda) asks how to
implement a source step. Reversing the question could require a source
explanation for each individual register update.

## Keep the relevant facts in view

* Explain variables and witnesses where introduced. A witness may record
  a choice that matters later. Say what we would lose by forgetting it.
* Refresh just the fact needed from an earlier file. “The realization
  already advanced by `d`” may be all the reader needs to remember.
* Keep equations short. Before a long proof, explain the decisive step
  in computational terms. For example, in a [stack](Towers/Skew/Composition.agda),
  resuming takes `d`, the lower layer reports `m`, and observing takes `u`.
  The upper layer must explain `(d ⋆ m) ⋆ u`, even when the machine did
  nothing between the two switches.
* Keep the vocabulary of [Naming in Towers](NAMING.md) stable across
  files.

Read the header again without looking at the imports. Could the reader
now predict what the main theorem will ask for and what it will give back?
