# Writing in Towers

**Spend clanker tokens to spare squishy tokens.**

The writer (especially if clanker) should spend considerably more tokens thinking about
the documents being written than the reader (especially if squishy) should spend reading it.

Write for a computer scientist who understands computation and may never have
studied category theory (isn't allergic to it, but is as forgetful as a functor).
One such reader is the author returning six months later.
Even a reader who understood the previous file yesterday
may have forgotten which way a particular span goes.

## Explain why the file deserves to exist

Start an Agda file with a short summary of its contribution
in terms relevant to the expected reader profile--here, in computational terms.

**What does the author understand that the reader doesn't yet understand?**
Convey that understanding.

Depending on the file, this may involve explaining

* What computational problem motivates a definition.
* What distinction between apparently similar concepts matters in practice.
* What makes a theorem interesting, surprising or difficult.
* What insight makes the solution possible.
* What a user can expect and what the implementation must provide.
* Why a seemingly reasonable alternative fails.

These are prompts for thought. You needn't address them all.

**Lead with the answer.** Avoid opening with a rhetorical question.
The reader came here to learn something. Tell them what you've learned.

**Explain the substance.** A list of definitions and theorems tells the
reader little they couldn't discover by skimming the code. Explain how
they fit together and why anyone would care.

**Respect the reader's intelligence.** Write for a fellow computer
scientist. An example earns its place when it makes a difficult concept
easier to understand. A contrived example that takes more explaining
than the concept itself is a liability. Sometimes the general case is
already perfectly understandable.

**Respect the reader's attention.** Leave explanations specific to
individual definitions and theorems beside them. Introduce mathematical
terminology and references where they help explain the construction.
A file that merely re-exports other modules may need no header at all.

**Respect the mathematics.** Check every informal claim against the
formal definitions. Distinguish existence from uniqueness, possibility
from necessity, and sufficient conditions from necessary ones. Don't
quietly assume an operational protocol that the formalism leaves
unspecified.

### Example

[Skew.Interpretability](Towers/Skew/Interpretability.agda) requires us
to interpret only roundtrips from realization to observation. Yet all
six variants of interpretability still compose. The header explains
why the lower layer's answer, together with the slack at both ends,
gives the upper layer exactly the kind of roundtrip it can interpret.

The individual grades of interpretability are explained where they
are defined.

## Name and explain constructions where they appear

Name public operations for what they do in a computation.
Give the categorical name in a comment beside the construction.
Introduce the general abstraction into the proof when it makes the proof easier to
follow or lets several results share an argument.

Cite relevant prior work by key from [towers.bib](towers.bib).
Keep the explanation of a construction where it is defined.

## Explain definitions and theorem

Explain what definitions say and what theorems mean
in a comment before appearing before their statement.

Explain the argument by which a theorem is proven
in a comment after the statement and before the proof.

Pick evocative names for the argument variables,
and explain what they mean in a comment.

As much as possible, keep the conclusions strong and general,
the hypotheses weak and narrow, relevant to the conclusion—and
all of it computationally meaningful.

Name the hypothesis that makes the conclusion possible.
If dropping it breaks the result, say what goes wrong and link the counterexample.
Distinguish what the proof needs from what we know to be necessary.
For a special case, say what useful situation it excludes.

## Give the same concept the same name

Use the module qualifier to distinguish [straight interpretability](Towers/Straight/Interpretability.agda)
from [skew interpretability](Towers/Skew/Interpretability.agda).
In both cases a transition of the bridge `B` tells us what happened
at each level. The difference is which endpoints we consider.

* In a straight implementation, we may start and stop at any bridge state.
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

Use `converseSpan` to exchange the roles of a straight implementation.
For a pair of independent journeys,
[`reverseSkew`](Towers/Experiments/Independent/Pair.agda)
also exchanges observation and realization points. Time still runs
forward. Check which hypotheses hold in the new direction.

Use Abstract and Concrete when the distinction matters. For example,
[strong step realizability](Towers/Straight/Realizability.agda) asks how to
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

## Before committing

Read the header without looking at the code.

* Did you learn something?
* Is it true?
* Is it the most interesting thing about this file?
* Could you convey the same understanding in fewer words?
* Would the header still make sense if you came back in six months
  and had forgotten which way the spans go?
