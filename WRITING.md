# Writing in Towers

**Spend clanker tokens to spare squishy tokens.**

Write for a computer scientist who understands computation and may never
have studied category theory. One such reader is the author returning
six months later. Even a reader who understood the previous file yesterday
may have forgotten which way a particular span goes.

## Give the reader a reason to open the file

Start with a short paragraph saying what the file defines or proves and
why it matters for computations. If it solves a problem left open by
another construction, say what gets stuck. Then give a small example
in which the difficulty actually arises.

For instance, here is one way to introduce [Lagging.Span](Towers/Skew/Lagging/Span.agda).

> Can a debugger give an answer at every interruption if it can read
> variables only at safe points? Yes, provided it can always reach one
> within budget. Its answer must include how to get there.
>
> Interrupt an assignment just before the store. The answer for `x`
> is “finish the store, then read stack slot 3”. The debugger can give
> that instruction now. It can only give the new value after the store.

Only then introduce the categorical construction. Explain which pieces
of the example the mathematics names and what its laws require. Here
the identity layer remembers where we stopped. The comma construction
keeps the transition from there to the safe point. A pullback would
require the two points to coincide.

Cite relevant prior work by key from [towers.bib](towers.bib).
Keep the explanation of a construction where it is defined.

## Explain the choices in a theorem

Say what the caller supplies, what the implementation gets to choose,
and what must hold for every choice. A change in who chooses can be
the whole point of a theorem.

For example, suppose two stack frames represent the same abstract state.
Can we resume in *some* suitable frame? Can we resume in *whichever*
frame the caller specifies? Keeping the current frame may solve the
first problem even when we cannot move it to the other address.

Name the hypothesis that makes the conclusion possible. If dropping it
breaks the result, say what goes wrong and link the counterexample.
Distinguish what the proof needs from what we know to be necessary.
For a special case, say what useful situation it excludes.

## Give the same concept the same name

Put the context in the module qualifier. Write `Implementation.isSound`
and `Skew.isSound`. Explain the difference once, where it arises.
An aligned implementation has one concrete leg to check. A skew
implementation has two, one for observation and one for realization.

## Make the most of the symmetry of spans

With spans we often get two properties for the price of one. Before
defining a property for observation, ask what it says about realization
when we exchange the two computations. Explain both readings. Wherever
possible, give the definition and proof once and obtain the other
direction by exchanging roles. Time still goes forward.

Describe trips in terms of *home* and *away*. Either computation can
be home. Say which is which in each example.

* On a [one-way trip](Towers/Skew/Trip.agda) we switch from home to
  away. With the concrete computation at home we observe. With the
  abstract one at home we realize. In either case we must account
  for any extra work needed to reach a safe point.
* On an [excursion](Towers/Skew/Excursion.agda) we perform a given
  transition away. What transition at home accounts for the whole trip?
* On a [spot trip](Towers/Skew/SpotTrip.agda) we ask to
  switch straight back. How much can a spot inspection change?
* On a [round trip](Towers/Skew/RoundtripRecovery.agda) we translate
  a transition there and back. How much of it do we recover?

Starting with partial functors would build a direction into the
representation. To read a span as a partial functor from left to
right, its left leg must be a full embedding. Turning the span around
gives us no such guarantee for the other leg.

Carry soundness separately. For an aligned implementation, fix the
witnesses and ask whether each concrete transition lifts uniquely.
Say explicitly when the concrete state must also determine its witness.
The current [skew definition](Towers/Skew/Soundness.agda) requires both
properties of each concrete leg, on the left for observation and on
the right for realization.

## Keep the relevant facts in view

* Explain variables and witnesses where introduced. A witness may record
  a choice that matters later. Say what we would lose by forgetting it.
* Refresh just the fact needed from an earlier file. “The realization
  already advanced by `d`” may be all the reader needs to remember.
* Keep equations short. Before a long proof, explain the decisive step
  in computational terms. For example, if the lower layer reports `m`,
  the upper layer must explain `d ⋆ m`. Otherwise the work done while
  resuming disappears from the account.
* Keep the vocabulary of [Naming in Towers](NAMING.md) stable across
  files.

Read the header again without looking at the imports. Could the reader
now predict what the main theorem will ask for and what it will give back?
