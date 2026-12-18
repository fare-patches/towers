# Thesis correspondence

Run `make check` with the [pinned dependencies](composition.md#checking-the-proofs).
The reference is the chapter *Properties of Implementations* in `10-semantics.tex`.
The original implementation records supply witnesses. The general span
development distinguishes chosen lifts from mere existence.

## §§3.1 and 3.3.1 — Partiality, soundness and category laws

[Implementation](Towers/Implementation.agda) restricts the concrete category
to the full subcategory on observable states. Its interpretation functor
carries every effect between chosen endpoints. An effect need not have a
canonical decomposition.

### Soundness and fullness of the concrete leg

[Fullness](Towers/Fullness.agda) starts with an arbitrary span
$A \xleftarrow{\phi} O \xrightarrow{j} C$.
`Sound` means that $j$ is fully faithful. For fixed $x,y$ in $O$, the
map from $O(x,y)$ to $C(j(x),j(y))$ is an equivalence. Every concrete
effect between those endpoints therefore has a unique lift. Different
observable witnesses can still lie over the same concrete state.
`Original.sound` holds because the full inclusion acts by identity on
each hom-set.

`sound-id` and `sound-compose` prove closure for arbitrary spans. In the
pullback, the second projection inherits full faithfulness from the upper
concrete leg. Composing it with the lower concrete leg gives the result.
[Category](Towers/Category.agda) packages these laws as `SoundSpans` and
its ordinary quotient `SoundSpanCategory`.

For fixed $x,y$ in $O$, `IsFull` says that every concrete effect from
$j(x)$ to $j(y)$ has a preimage in $O(x,y)$. `Justification.Justifies` is
equivalent. It explicitly asks for an abstract effect related to the
given concrete effect by that same span. It says nothing about what
external observers can distinguish.

* `IsFull` uses Cubical's propositionally truncated existence.
  `HasLifts` supplies a preimage. Both hold for the identity, compose,
  and follow from the original implementation record.
* `Meaning.Determined` requires equal abstract images whenever the
  concrete images agree, for fixed endpoints. It holds for identities,
  composes, and follows from faithfulness of $j$.
* With fullness, this agreement is necessary and sufficient for a
  functorial interpretation of all concrete effects between those
  witnesses that agrees with $\phi$. The interpretation is unique on
  each hom-set. `Descent` eliminates truncation into the abstract hom-set
  using agreement, without choosing representatives.

[Ambiguity](Towers/Ambiguity.agda) checks three one-state examples.
A concrete effect can be missing, two lifts can disagree on its meaning,
or two distinct lifts can agree. The last case admits an interpretation
even though the concrete leg is unfaithful. The proof `unsound` shows
that fullness and agreement together are strictly weaker than `Sound`.

### Category laws for the original representation

[Laws](Towers/Laws.agda) packages a category with its simplicity predicate as
a system. A span carries its own observation witnesses and interpretation.
`realize` supplies the endpoint predicates to the original implementation
record. Composition uses the original implementation composition.
`left`, `right` and `assoc` are paths of spans. Univalence removes unit
witnesses and reassociates nested pairs without assuming proof irrelevance.
`Implementations` is a wild category, with arrows from abstract to concrete.
Its raw hom types need not be sets.

### Ordinary categories and wild bicategories

[Category](Towers/Category.agda) proves the laws at two levels.

* In `ImplementationBicategory`, a 1-cell carries an implementation, a
  presenting span, and an isomorphism from its canonical span to the
  presentation. A 2-cell is a map of the presenting spans. Thus the
  specialized composition `seq` can compute with the observation witnesses
  while the general path pullback supplies the associator and unitors.
* In `ImplementationCategory`, the arrows are classes of 1-cells under
  invertible comparisons. Horizontal composition respects this relation.
  The unitors and associator give equalities in the quotient, whose hom
  types are sets. `Forgetful.represents` identifies every presentation with its
  canonical implementation. `Forgetful.arrow-id` and `Forgetful.arrow-seq` show that
  the original identity and composition induce the category operations.
  `Forgetful.forgetToSpans` is the functor into the ordinary category of spans.

Why keep the wild version? [ObservationWitnesses](Towers/Counterexamples/ObservationWitnesses.agda)
gives two obstructions. Two Boolean witnesses per state can be exchanged
without changing any underlying transition. By univalence this yields
a nonconstant loop of implementations. One universe higher a comparison
can choose a type as the output observation witness while preserving
every state and arrow. The same Boolean swap then gives a nonconstant
loop of comparisons. An ordinary bicategory requires the comparisons
between fixed 1-cells to form a set. Keeping these comparisons intact
therefore calls for wild hom-categories. We require natural isomorphisms
and the triangle and pentagon paths, with no further higher coherence.

### Adding properties

`Composable` supplies evidence on identities and combines evidence under
`seq`. The operation `_and_` combines two such packages componentwise.
A `Closed` structure specifies the presenting data and its identity and
composition operations, together with a `preserves` condition on 2-cells.
It must hold for identities, both compositions and both directions of
the unitors and associator. Proof-relevant actions belong in the base
bicategory. The additional condition is propositional.

[Towers.Strong](Towers/Strong.agda) builds `StronglyCompleteBicategory`
and `StronglyCompleteCategory` for `total and cofull`. The graph of a
chosen representative marks an object by a state and a path from its
representative to that object. Composition pairs marks. A comparison
acts on marks and preserves selected arrows. The equivalence
`Towers.Strong.comparisons` identifies this data with a span map,
a path in each fiber carrying the chosen representative to the target
choice, and preservation of selected arrows. The path includes the
proof of meaning. `representatives` extracts it from a comparison.

[Towers.Sections](Towers/Sections.agda) builds `SectionedBicategory` and
`SectionedCategory` over sectioned spans. The presenting isomorphism
carries the section forward with its law. Every comparison between
presentations preserves their sections.

`Forgetful.bicategory P` and `Forgetful.category P` retain the evidence
on 1-cells and allow every comparison. The equivalent policy `allowAll`
uses the unit proposition. In `ForgetfulStronglyCompleteCategory`, two
choices on the same implementation always give the same arrow.

Properties with interface or budget hypotheses qualify once those hypotheses
are guaranteed for every composable pair of the systems under consideration.

### Preserving chosen lifts

[Towers.Split](Towers/Split.agda) gives the stricter `CofullBicategory`
and `CofullCategory`. Fix the two observable endpoints. A concrete effect
is selected if lifting its interpretation gives back that very effect.
A comparison must send every selected effect to a selected effect.
Consequently an invertible comparison relates the choices in both
directions. This is stronger than knowing that some lift exists.

In the path pullback an effect is selected precisely when both component
effects are selected. The associator rebrackets those effects, retaining
both matches. `Composition.comparison` proves that the passage between
Towers' specialized composite and the general pullback preserves selection
in both directions. This also covers the normalization of observation
witnesses in the inverse map.

The condition concerns chosen effects at fixed endpoints. It imposes
no condition on the choice of an initial representation by totality.

[Functorial sections](composition.md#functorial-sections) address the
separate question of choosing representations and effects coherently.
They do not imply cofullness in general.

## §3.2.2 — Completeness

[Identity](Towers/Identity.agda) gives the identity proofs. See
[Lifting](Towers/Lifting.agda), [Climbing](Towers/Climbing.agda) and
[Implementation](Towers/Implementation.agda) for the definitions and composites.

| Property | Identity | Composition | Sufficient conditions |
| --- | --- | --- | --- |
| Unrestricted completeness | `strong→complete strong` | `unrestricted-compose` | None |
| Completeness for simple arrows | `complete` | `complete-compose` | Middle tests compatible, automatic for a shared system |
| Totality | `total` | `total-compose` | None |
| Cofullness | `cofull` | `cofull-compose` | None |
| Strong completeness | `strong` | `strong-compose` | None |
| Prefix completeness | `prefix-complete` | `prefix-compose` | Identity overshoot allowed for the unit. For composition see below. |

Totality is co-surjectivity on objects. Cofullness is fullness of the
interpretation functor. Fixing representations rules out no abstract effect.
The inclusion of observable states is full independently. Strong completeness
is the conjunction. It implies unrestricted completeness. Conversely,
unrestricted completeness plus conversion between representations of the
same meaning implies cofullness. Conversion lifts the identity along the
specified equality of meanings.

**Prefix completeness** (`IsPrefixComplete`, called *weak completeness* in
the thesis) means that from each observable representative, every requested
abstract arrow $h$ occurs as the first factor of a realizable effect
$\phi(g) = h \star k$, where $k$ is simple. The factorization takes place
in the abstract category. It requires neither a canonical history nor
an observable intermediate state at the end of $h$.

**Correction to the blanket composition claim.** In [Overshoot](Towers/Overshoot.agda)
the top has 0 → 1, the middle has 0 → 1 → 2, and the bottom jumps 0 → 2.
The lower layer realizes a request for 1 by overshooting to 2. The upper
layer sees only 0 and 1. Both are prefix complete, yet the composite cannot
realize the request even with overshoot. All simplicity tests accept all
arrows. A sufficient repair is that the upper layer accepts each possible
lower overshoot from an observable state, yielding an observable endpoint
and a simple abstract effect, and that abstract overshoots compose.

### How prefix completeness and observability correspond

[Suffix](Towers/Suffix.agda) gives two conditions on a span
$X \xleftarrow{F} E \xrightarrow{G} Y$. Start at an object $x$ of $E$.

* `Extend` asks that every effect from $F(x)$ can be followed by a simple
  suffix so the composite is $F(g)$ for some $g$ from $x$.
* `Transfer` asks that every **simple** effect from $F(x)$ lifts exactly
  to an effect $g$ from $x$ with $G(g)$ simple.

| Requested side | Extend | Transfer |
| --- | --- | --- |
| Abstract, $F=\phi$ | Prefix completeness | Completeness for simple effects |
| Concrete, $F=j$ | Observability | Observation and simplicity preserved along simple effects |

Exchanging the legs swaps rows. In each composition theorem, pair an
extension on one side with a transfer from the other side. For prefix
completeness, the upper layer interprets the lower overshoot. For
observability, the lower layer lifts the upper recovery. The suffixes
compose in the abstract and concrete categories respectively.

This symmetry is exact for the **statements on spans**. It need not give
a duality of categories of implementations. The reversed span would require
$\phi$ to serve as the concrete inclusion. In general it need not even
be faithful. Taking opposite categories would turn suffixes into prefixes.

If middle policies differ, write $S_U$ for upper concrete simplicity and
$S_L$ for lower abstract simplicity. A sufficient match for prefix completeness
is $S_L \subseteq S_U$ (`OvershootCompatibility.Compatible`). Recovery uses
$S_U \subseteq S_L$ (`Composition.MiddleCompatible`).

With a shared middle policy and simple effects closed under identities and
composition, `PrefixCompleteImplementations` and `ObservableImplementations` are wild
categories. The identity and composition operations first produce witnesses.
Only membership in each subcategory is propositionally truncated, so the
laws compare spans independently of the choice of witnesses.

## §3.2.3 — Advancement and liveness

`ImmediateProgress` names the former one-arrow `IsLive`. It requires an
actual factorization of the given arrow. [Runs](Towers/Runs.agda) reserves
`IsLive` for eventual progress. See the [composition table](climbing.md)
for the cut hypothesis, the skipped-prefix counterexample and strong liveness.

[Bounds](Towers/Bounds.agda) distinguishes chosen step boundaries from
arbitrary cuts. `Uniform` supplies a concrete threshold for every abstract
threshold. `bounded→live` needs evidence that executions reach the threshold.
Positive real increments alone can have a finite sum. `count-diverges`
supplies this evidence for counting steps. `BoundedStrong` uses a fixed
number of steps. Use the atomic test for strong step preservation.
`bounded→strong` and `step→strong` prove the corresponding implications.
The identity realizes the same thresholds and preserves atomic steps.

## §3.2.4 — Co-liveness

[Progress](Towers/Progress.agda) proves co-liveness composes at matching
advancement structures. Relevance implies advance preservation.
[Terminal](Towers/Terminal.agda) refutes the thesis's sufficient condition
for relevance to imply co-liveness. The abstract system has no advances.
The concrete system can advance from an observable state to an invisible
terminal state. Relevance is vacuous and non-advances preserve observability.

A sufficient repair requires reachable terminal states to be observable.
Recovery plus reflection of observation along non-advances suffices.
For the reverse construction of relevance we require a recovered prefix
to have advanced at both levels or still admit abstract progress.
For identity relevance we assume decidable advancement and preservation
of enabledness by non-advancing effects.

## §3.2.5 — Observability

[Observation](Towers/Observation.agda) defines restricted, budgeted and
strong variants. Strong observation gives a meaning on reachable states
independent of the recovery up to the supplied relation. Agreement with
the original interpretation uses safe identities. The identity case needs
safe futures to agree modulo that relation. [Composition](composition.md)
covers ordinary recovery and its counterexample.

## §§2.3 and 3.3 — Parallel systems

[Parallel](Towers/Parallel.agda) constructs independent products and proves
componentwise completeness and recovery. A barrier on a decidable selection
recovers those components and proves that all others perform identity effects.
The proof assumes identities are safe. It does not assume the product can
execute on an arbitrary shared machine.

## Remaining work

Audit the stronger liveness and observation variants individually for
composition and hypotheses. Formalize the general control constructions,
communication constraints and the remaining examples from Chapter 2.
This development does not cover later thesis chapters.

## Diagram audit

The identifiers below refer to the supplied `diagram-db.lisp`. Black data
are inputs and blue data are witnesses. [Diagrams](Towers/Diagrams.agda)
keeps the written variants distinct where the prose changes a label.

| Diagram | Agda reading and editorial action |
| --- | --- |
| `soundness`, `completeness` | The original full inclusion satisfies `Sound`. The reverse direction uses `Unrestricted`. Neither carries a simplicity budget. |
| `totality`, `fullness` | `IsTotal`, `IsCofull`. Rename the second in the thesis. Both concrete endpoints are inputs for cofullness. |
| `step-completeness` | `StepComplete` limits the request to A₁ and allows arbitrary C. The lower layer may need to lift a non-atomic effect. |
| `weak-completeness` | `PrefixComplete` uses A. `IsPrefixComplete` allows the prose's optional Aˢ restriction. Label the restricted variant separately. Both have checked counterexamples to unconditional composition. |
| `non-advancing-preserves-observability` | `Forward` supplies both the endpoint and the Aˢ conclusion. The reversed diagram uses `Backward`. Both compose. `PreservesObservation` alone only supplies the endpoint. State whether simple means non-advancing here. |
| `liveness`, `bounded-liveness` | Interior cuts are permitted. `ImmediateProgress` concerns a single advancing effect and should not be called liveness. |
| `strong-liveness`, `bounded-strong-liveness` | Use actual atomic boundaries. `MeasuredStrong` tests the cumulative effect of an arbitrary segment. The step count specialization requires its own bound. |
| `relevance`, `advance-preservation` | The abstract advance in the premise witnesses enabledness. The output advance can differ. Relevance tests the whole extended concrete arrow. The terminal counterexample satisfies the forward diagram even with the Aˢ conclusion. |
| `observability`, `observability-3` | Only the suffix is constrained. Its observable endpoint suffices for the functor to interpret the whole composite. The two recovery effects require closure for composition. |

The thesis calls the concrete inclusion injective. Agda permits distinct
witnesses of observability for one state. Require proposition-valued fibers
when literal injectivity of the inclusion on objects is intended.
