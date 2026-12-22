# Writing in Towers

**Spend clanker tokens to spare squishy tokens.**

Write for a computer scientist who understands computation and may never
have studied category theory. One such reader is the author returning
six months later. Even a reader who understood the previous file yesterday
may have forgotten which way a particular span goes.

## Give the reader a reason to open the file

**Description, payoff, example, theorems.**
Use that order in an Agda file's header.

1. **Description.** Describe what this file contributes from the point of view
   of a computer scientist, not of a category theorist.
   What computational intuition describes the mathematical objects?

2. **Payoff.**
   What can we now do with those constructs, and under what conditions?
   Once again, from the point of view of the computer scientist.

3. **Example.**
   Show the construction at work where the difficulty arises.
   Focus on what is material to the payoff rather than construction details.
   Always in terms understandble by a computer scientist.

4. **Theorems.**
   State the guarantees and the hypotheses they need.
   Flag any stronger conclusion a reader might reasonably expect.
   Use the vocabulary of the computer scientist.

5. **Literature.**
   Compare to related works in the literature, if any are relevant.
   Here it's OK to contrast with concepts from Category Theory and other fields of Mathematics.

With help from the human, identify some file(s) he is proud of
and try to follow the good patterns.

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

Put the context in the module qualifier. Write `Implementation.Interpretability`
and `Skew.Interpretability`. Explain the difference once, where it arises.
The aligned span supplies its own transition correspondence.
In the skew case we have to specify one.

In formal names, say *transition* for what a computation does and
*correspondence* for what relates transitions across layers. Reserve
*effect* for informal explanations of what must be preserved. For
example, two transitions can leave the machine in the same state
even though only one emitted a byte.

## Make the most of the symmetry of spans

With spans we often get two properties for the price of one. Before
defining a property for observation, ask what it says about realization
when we exchange the two computations. Wherever possible, give the
definition and proof once and obtain the other direction by exchanging
roles.

**Choose public names by asking whether both directions are useful.**
For trips, excursions and budgets, use Home and Away and explain both
readings. For interpretability, liveness and progress preservation, use Abstract
and Concrete in definitions and theorem statements. A reader asking
whether concrete work makes abstract progress should see which is which.
Use symmetry inside the proof whenever it helps.

**By default, the abstract computation is Home and the concrete
computation is Away.** Give the direct witness in this orientation
first. We realize an abstract state, do the work in the concrete
computation and observe the result back in the abstract computation.
Make the exchange explicit when starting from the concrete side.

The first span goes from Home (left) to Away (right).
Home is the point of departure. Name every state and transition
relative to that choice, including those on the return span. In
[Crossings](Towers/Implementation.agda) the return span points back, so
`Coming.homeState` uses its right leg. Time still goes forward.

Write the common construction first, then specialize it.

| Home | Away | Going | Coming |
| --- | --- | --- | --- |
| Abstract | Concrete | Realize | Observe |
| Concrete | Abstract | Observe | Realize |

Use `converseSpan` to exchange roles for an aligned implementation and
`reverseSkew` for a skew one. The latter reverses the history span and exchanges
the two families of safe points.
In either case state any additional hypotheses in the chosen direction.

* A [trip](Towers/Trips.agda) brings us home. The departure
  witness is given. When away in the concrete computation we return
  by observation. When away in the abstract computation we return by
  realization. Account for any extra work to reach a safe point.
* On an [excursion](Towers/Skew/Excursion.agda) we perform a given
  transition away. What transition at home accounts for the whole trip?
* On a [spot trip](Towers/Skew/SpotTrip.agda) we ask to
  switch straight back. How much can a spot inspection change?
* On a [round trip](Towers/Skew/Excursion.agda) we translate
  a transition there and back. How much of it do we recover?

Starting with partial functors would build a direction into the
representation. To read a span as a partial functor from left to
right, its left leg must be a full embedding. Turning the span around
gives us no such guarantee for the other leg.

Carry [interpretability](Towers/Skew/Interpretability.agda) separately. Fix the
realization and observation and ask whether every concrete transition
in between has a unique abstract interpretation. Reversing
the question would rule out many useful implementations. A machine
can do internal work that the abstract computation never sees.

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
