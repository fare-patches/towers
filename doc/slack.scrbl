#lang scribble/acmart @acmsmall @screen @review @nonacm
@; Skeleton of a paper about Towers. Build with: make -C doc
@; Each section has a short summary, the Agda files it relies on,
@; what remains to be done, and a page budget.
@; Budgets add up to 24 pages. POPL 2027 allowed 25, without bibliography or appendices.
@;
@; These are notes, not prose to polish. The author writes the text of the paper,
@; and personally reviews every definition and theorem that it cites.

@(begin
  (require racket/list scriblib/bibtex)
  (define-bibtex-cite "build/references.bib" ~cite citet generate-bibliography)
  (define (pages n) (emph (format "[~a pages]" n)))
  (define (agda . files) (para (bold "Agda: ") (add-between files ", ")))
  (define (todo . x) (para (bold "To do: ") x)))

@title[#:short "A Common Future"]{A Common Future: How Slack Solves the Alignment Problem
  (for Implementation Safe Points)}

@; This branch holds the final version, with names. Anonymize in branch paper-anonymous:
@; add the anonymous option to the first line, remove the author and the acknowledgments.
@; Refer to previous work in the third person here too, to keep the difference small.
@author[#:affiliation @affiliation[#:institution "FormalFoundry.ai"
                                   #:country "USA"]
        #:email @email{fahree@"@"gmail.com}]{François-René Rideau}

@abstract{
  Garbage collection, persistence and migration must all stop a running program,
  make sense of its state, and resume it.
  That a compiler is correct does not tell us how.
  This takes points where we can cross between the two levels of abstraction.
  When we stack independently written layers,
  these points may never coincide.
  We let each layer advance to a common future instead of requiring that they agree on the present.
  This common future relates the two ends of the stack.
  We compute it from the layers themselves, without reopening their proofs.
  The ability to observe, to resume, and to make progress within a bound then composes.
  The theory is mechanized in Cubical Agda.
}

@section[#:tag "intro"]{Introduction}
@pages[2]

The semantics of a program should not have to mention
the garbage collector that scans its memory, the system that saves it to disk,
or the one that moves it to another machine.
Can we still prove that they see the true state of the computation and resume it correctly,
through any number of layers verified independently?

To implement a computation correctly is one problem.
To provide access to it while it runs is another.
Besides garbage collection, persistence and migration,
we need such access for just-in-time compilation, exception handling, instrumentation, debugging,
control of I/O, consensus between replicas, or zero-knowledge proofs of execution.
Each time, we must go through many layers, written by people who never talked to each other.
Existing solutions align safe points by hand, across all the layers.
This is our @emph{alignment problem}: the more layers, the fewer points where they all agree.

We assume that from outside the computation, we can stop the machine and run it a few steps further.
We do not assume that the program cooperates, or that its semantics mentions any of it.

Contributions:
@itemlist[#:style 'ordered
  @item{Separate the points where we can observe from those where we can resume,
        and relate them through a common bridge.}
  @item{Compose layers through a common future of the computation between them.
        Observability, realizability and bounded liveness compose without any further hypothesis.}
  @item{Recognize in this common future what simulation proofs do by hand
        when they enlarge a relation so that one side may run ahead of the other.}
  @item{Show that a whole session of interruptions, observations and resumptions
        through the stack tells the story of a single run.}
  @item{Migrate a program from optimized to unoptimized code,
        through two passes whose safe points do not match.}
  @item{Mechanize it all in Cubical Agda.}]

@section[#:tag "access"]{Correct Is Not Accessible}
@pages[1.5]

A garbage collector cannot scan the memory just anywhere.
Between two safe points, a pointer may be in a register that nobody told it about,
or an object half initialized.
The compiler may be correct all the same: its theorem is about what the program does,
not about where we can stop it.

The problem remains when we strip away the collector, the memory and the compiler.
Take a flag that we can set and clear, implemented by itself.
Suppose we can only resume with the flag clear, and only observe with it set.
The identity relation is a bisimulation, yet it says nothing about where we can cross.
Neither set of crossing points supports a simulation by itself.
With a little slack, we can nevertheless always observe and always resume.

@agda["Examples/Observability (MissingLift.Alternating)"
      "Appendix/Simulation"]

@section[#:tag "bridges"]{Implementations as Bridges}
@pages[3]

A computation is a category of states and transitions.
An implementation relates two computations through a bridge,
each transition of which accounts for a run on both sides.
Mark the states of the bridge where we can realize, and those where we can observe.
Slack is the simple work it takes to reach them.
Four questions: What does it mean? How do I resume it? How do I get results?
Does it get anywhere?

Each answer is also a program.
A proof that we can always observe is a function:
give it a run since we last resumed,
and it returns the slack to spend, the point we reach, and the run to report.
Keep the data, discard the witnesses that are mere propositions,
and together these functions form a protocol to interact with a running program,
even in a language without dependent types.
What we discard becomes the contract that each implementer promises to keep.
@citet{Rideau2018} extracts such a protocol from the properties of straight implementations.
We do the same for skew ones.

@agda["Bridge" "Test" "Return" "Skew/Base" "Skew/Interpretability" "Liveness/Base"]
@todo{One figure for the bridge, one for a roundtrip.
      No category theory beyond categories and functors.}
@todo{A small table with each property next to the signature of its function.}

@section[#:tag "parity"]{Safe Points Do Not Stack}
@pages[1.5]

The upper layer has safe points at odd ticks, the lower one at even ticks.
Each layer is live, yet after the start they never agree again.
If we require that they agree, the stack never reports any progress.
Accounting for progress and reaching a point where we can report it are two distinct obligations.

@agda["Examples/Liveness (Parity)" "Straight/Composition"]

@section[#:tag "common-future"]{Agree on a Future, Not on the Present}
@pages[4]

Neither layer is ahead of the other, so neither can wait for the other.
Record instead how each can advance to a state that both can reach.
This common future may advance, but it cannot be revised.
Tests on intermediate slack become part of what qualifies as a crossing point,
so that only the outermost test remains visible.

Main theorem: all grades of Interpretability, Observability, Realizability,
Bounded Liveness and Halted Soundness compose. Stacking is associative.
The odd and even ticks now make progress within two ticks.

What it costs: we must remember the slack, and it may commit us to a choice.

@agda["Skew/Composition" "Skew/Interpretability" "Skew/Liveness" "Skew/Progress"
      "Skew/Associativity" "Examples/BranchChoice (PrematureChoice)"]
@todo{One figure for the composition, one for the odd and even ticks.}

@section[#:tag "who"]{Who Chooses, and What Counts as Progress}
@pages[2]

A compiler may settle a choice that the specification leaves open.
It may not settle a choice that belongs to someone else.
It can pick the order in which to evaluate two arguments, but not what the user will type;
and a replica cannot decide alone what the others have yet to agree on.
The same fork illustrates both cases.
As for progress, a machine that spins forever can be bisimilar to one that does useful work.
We must say which steps count, and when they must pay off.

@agda["Examples/BranchChoice" "Examples/Residual (Spinning)" "Liveness/Progress"]

@section[#:tag "sessions"]{Sessions}
@pages[2.5]

Pause a program in a debugger, look at its state, resume, and pause it again a bit later.
We expect everything we saw to belong to one and the same run.
The same goes for a program saved to disk every minute, or migrated every night.
So resume, run, interrupt, observe, and start over, as many times as we like.
Each roundtrip yields a transition of the bridge that starts where the previous one ended.
Composed, they make a single run of the bridge,
hence a single abstract run that all the reports fit,
and a single concrete run with the matching effects.
State what the caller must remember, who controls each segment,
and how long the caller may have to wait.

@todo{@bold{Theorem to state and prove.}
      Treat separately a caller who observes a copy while the original machine continues:
      the slack spent on the copy may take a branch that the machine never takes.}

@section[#:tag "enlarge"]{Enlarging the Relation, in a Principled Way}
@pages[2]

To prove a compiler pass correct, we often relate states that do not quite match,
because one side has already done some work that the other has yet to do.
To compose two simulations, we ask for a middle state that both layers @emph{match}.
Skew composition asks for a middle state that both layers can @emph{reach}.
This enlarges the relation, and slack is the evidence.

Compared with enlarging the relation by hand:
@itemlist[
  @item{We compute it from the two layers, without looking inside their proofs.}
  @item{Neither side need be ahead.}
  @item{We cannot enlarge it into nonsense: Interpretability still composes.}
  @item{It remembers the work that reconciles the two sides, which we must still run or account for.}
  @item{Which states we relate is one question. Where crossing is cheap enough is another.}]

Why this relation and not another? It is the most general of its kind.
Any other way to reconcile the two layers by advancing both, coherently as they run,
factors through it in exactly one way.

Could we not add such access to the semantics of the program instead?
The components of CompCertO @~cite{Koenig2021} interact with the outside
when the program makes a call or returns.
But we may want to stop the program at any time, even halfway through the answer to a source step.
We could turn each possible interruption into a call,
but every pass would then have to preserve every one of them.
That is aligning safe points by hand.
We mark crossing points on the bridge instead. They belong to the implementation, not to the program,
and passes need not preserve them.

Then again, a simulation relation is not part of the semantics either.
The simulations of CompCertO compose vertically
because the lower pass must answer every step of the middle language.
That is strong realizability, which skew implementations do not require.

@agda["Skew/Composition" "Appendix/CompCert" "Appendix/Simulation" "Appendix/StoredContinuations"]
@todo{@bold{Theorem to prove:} the common future is the most general enlargement,
      by the universal property of comma categories. Do not claim it until then.}
@todo{@bold{Example to work out:} derive the enlarged relation for the odd and even ticks
      of @secref["parity"], and compare it with the one we would write by hand.}
@todo{@bold{Separation to look for:} interrupt in the middle of an answer, or let the caller own a choice.
      What do simulations need in addition to give the same guarantee?}
@todo{Check our account of CompCertO against the paper and its proof of vertical composition.}

@section[#:tag "case"]{Case Study: Migrating Through Two Passes}
@pages[2.5]

Migration observes a computation through one implementation, and resumes it through another.
Saving a program to disk is a migration, and so is loading it back.
So is deoptimization, which migrates to a less optimized version of the same code.
That is the instance we prove.

Take two small compiler passes, with safe points that do not match and one visible output.
Interrupt the optimized code, recover the source state,
and resume in the unoptimized code without repeating the output.
Then replace one pass, and count which proofs have to change.

@todo{@bold{To write in Agda.} Choose passes that compiler writers recognize,
      e.g. constant propagation with a guard, then fusion of two instructions.
      Compare with on-stack replacement @~cite{DElia2018 Flueckiger2018}.}
@todo{The new implementation did not make the observation, so that it can resume after its own is not enough.
      It must be able to take over wherever the old one may stop.}

@section[#:tag "mechanization"]{Mechanization}
@pages[1]

What is proved, in how many lines, and under which assumptions.
Why Cubical Agda: crossings are programs, and states need not form a set.
How the definitions on paper match those in the code.

@todo{Table from each theorem to its Agda name. State any axiom or flag beyond Cubical Agda.}
@todo{@bold{Around May:} anonymize the paper and the proofs on branch @tt{paper-anonymous},
      never to be merged, and make the tarball to submit with @tt{git archive}.
      POPL 2027 did not let authors bring up in their response any proof left out of the submission.}
@itemlist[
  @item{Copy only the modules that the paper cites and what they import,
        a short README, and the table of theorems.}
  @item{Include the pinned Cubical sources, so as not to download them from a personal fork.}
  @item{Remove names from the license, the comments and the notes in the bibliography.}
  @item{Archive @tt|{HEAD^{tree}}| rather than @tt{HEAD}, or the tarball will contain the commit hash,
        which leads back to the public repository. Set @tt{--mtime}.}
  @item{List files to leave out as @tt{export-ignore} in @tt{.gitattributes}.}
  @item{Fail if a name remains outside a citation in the third person.
        Then check the proofs from a fresh copy.}]
The artifact itself comes after conditional acceptance, and is not anonymous.

@section[#:tag "related"]{Related Work}
@pages[1.5]

@itemlist[
  @item{@bold{Simulations and bisimulations} @~cite{Milner1971 Park1981}:
        they match steps, and do not say where we can cross.
        See @secref["enlarge"] for how we enlarge the relation.}
  @item{@bold{Alternating simulation} @~cite{deAlfaro2001}: who chooses each move.}
  @item{@bold{Verified compilers} @~cite{Leroy2009Backend CompCert2026}:
        interrupting the steps that implement a single source step.}
  @item{@bold{Refinement mappings} @~cite{Abadi1991 Lynch1995}:
        prophecy in the proof, waiting in the program.}
  @item{@bold{Liveness} @~cite{Attie2011}: infinite executions, as opposed to bounds that compose.}
  @item{@bold{PCLSRing, on-stack replacement, deoptimization}
        @~cite{Bawden1989 DElia2018 Flueckiger2018}: the same problem, one pair of layers at a time.}
  @item{@bold{First-class implementations} @~cite{Rideau2018}:
        straight implementations as a runtime protocol, without mechanization.
        We separate the points where we observe from those where we resume,
        stack layers whose safe points do not match, and prove it all in Agda.}]

@todo{Check each of these one-line summaries against the cited paper.}

@section[#:tag "conclusion"]{Conclusion}
@pages[0.5]

Layers need not agree on the present, as long as they share a possible future.
Next: who decides when to interrupt, and what to resume with.

@; In an appendix, as supplementary material if at all: batching and delta lenses,
@; history and prophecy, linearizability, mutual implementation, unitors,
@; independent tasks in parallel.

@(generate-bibliography)
