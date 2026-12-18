# When observability composes

An observable implementation can always bring an interrupted computation to one of its own safe points. At that point the machine may still be halfway through an operation of the language above it. To finish the upper operation, the lower implementation must realize the particular continuation chosen by the upper implementation, starting at the concrete state where it just stopped.

This note states the argument for categories of paths and partial interpretations. It develops the argument in François-René Rideau, [The Semantics of Reflective Systems](https://fare.tunes.org/tmp/phd/thesis.pdf), §§3.2.2 and 3.2.5. The formal statements are `Composition.observable-compose` and `Composition.complete-compose` in [Towers/Implementation.agda](Towers/Implementation.agda).

## Model

Write an implementation as a span $C \leftarrow O \xrightarrow{F} A$. In `Impl.Implementation`, the left leg includes the **full** subcategory on pairs of a concrete state and evidence for `isObservable`. Thus every concrete arrow between two chosen observable endpoints is available to the functor. The functor $F$ interprets those arrows in the abstract system. Distinct paths with the same endpoints may denote different arrows. The composite with $A\leftarrow U\xrightarrow{G}P$ has observable category $O\times_A U$. Its arrows are precisely those observable lower arrows whose interpretations are observable upper arrows.

Each implementation has its own `isSimpleA-hom` and `isSimpleC-hom`. Write $S_C$ for lower concrete simplicity and $S_P$ for upper abstract simplicity. At the shared middle level, distinguish $S_M^U$ (upper concrete) and $S_M^L$ (lower abstract). The sufficient hypotheses for the conjunction are

1. $S_M^U(u) \to S_M^L(u)$ for each middle arrow $u$ (`MiddleCompatible`).
2. Two composable $S_C$ arrows have $S_C$ composite (`BottomClosed`).

Using the same wide subcategory at each interface is one way to satisfy the hypotheses. The proofs below require neither identity closure nor proof irrelevance. The implementation records use witness types and their operations return actual witnesses.

* **Observability (safe-point recovery).** From an observable state $o$, take any concrete prefix $f:o\to x$. There exist a safe suffix $s:x\to y$ and an observable arrow $h:o\to y$ whose underlying concrete arrow is $s\circ f$. This last equation makes the whole recovered execution interpretable, even when the interruption itself has no interpretation. In a full observable subcategory the observable endpoint suffices.
* **Completeness on safe arrows (safe path lifting).** For each observable $o$ and each $u:F(o)\to a$ satisfying $S_M^L$, there exists an observable arrow $k:o\to y$ whose underlying arrow is in $S_C$ and whose interpretation is exactly $u$. This quantifies over every starting representation. The endpoint and the choice of lift may depend on that representation.

## Composition theorem

If both layers have safe-point recovery and safe path lifting with compatible middle parameters and composition-closed bottom simplicity, their composite has both properties.

**Recovery.** Start at a composite-observable state $o$ and interrupt after an arbitrary concrete prefix $f:o\to x$.

1. Lower recovery yields $s:x\to y$ in $S_C$ and $h=s\circ f$ in $O$. Thus $F(h):F(o)\to F(y)$ is a middle prefix starting at an upper-observable state.
2. Upper recovery on that prefix yields $u:F(y)\to z$ satisfying $S_M^U$, hence $S_M^L$, such that $u\circ F(h)$ belongs to $U$.
3. Lower lifting at **$y$** yields $k:y\to w$ observable and concrete-safe with $F(k)=u$. The recovery suffix $k\circ s$ is safe. The entire recovered path $k\circ h$ is lower-observable and its image is $u\circ F(h)$ by functoriality. Thus the entire path is composite-observable.

**Lifting.** Given a safe top arrow starting at $G(F(o))$, lift through $G$ from $F(o)$ to obtain an upper-observable, middle-safe arrow $u$. Lift $u$ through $F$ from $o$. The second lift is concrete-safe, belongs to the pullback together with $u$, and has the prescribed top interpretation. No uniqueness is required.

Only lower lifting is used for composite recovery. Upper lifting enters when proving composite lifting, which lets the argument iterate up a finite tower.

The endpoint of a lift in `IsComplete.proof` agrees with the prescribed endpoint by a path $p$, and the interpreted arrow agrees by a dependent path over $p$. For recovery, transport the upper endpoint’s observation witness backwards along $p$. For completeness, transport the upper lift’s endpoint witness and its arrow equation together along the equality of (endpoint, arrow) pairs. This works even if a state has several observation witnesses.

## If “safe” means bounded

For separate parameters it suffices that upper recovery outputs middle suffixes accepted by lower lifting, and that concatenating the two bottom suffixes fits the composite recovery parameter. Likewise upper lifts must land in the domain of lower lifting. This formulation also works for fixed length budgets, which generally fail closure under concatenation.

The current `_I∘_` always retains the bottom simplicity predicate. The following numerical variant requires a separately parameterized output predicate if the budget increases. For example, take additive path length and monotone bounds. Let lower and upper recovery cost at most $r_L$ and $r_U$ steps in their respective concrete machines. Suppose lifting a safe middle path of length at most $n$ costs at most $L(n)$ bottom steps, and lifting a safe top path of length at most $n$ costs at most $U(n)$ middle steps. Provided the domains include the bounds used, composite recovery costs at most $r_L+L(r_U)$ and composite lifting costs at most $L(U(n))$. The interrupted prefix is already executed and contributes nothing to the recovery budget.

## A finite counterexample

Take the following directed graphs, their free path categories, and all paths as safe.

| Level | Generating edges | Interpretation |
|---|---|---|
| Top | A single state $p$ | |
| Middle | $a_0\to a_1\to a_2$ | The full subcategory on $a_0,a_2$ maps to $p$ and its identity |
| Bottom | $c_0\to c_1$ | Every state and path is observable. The edge maps to $a_0\to a_1$ |

Lower recovery always chooses the identity suffix. In the middle, the only interruption needing a nonidentity suffix is at $a_1$, where $a_1\to a_2$ suffices. In the composite only $c_0$ is observable. After $c_0\to c_1$ the only available suffix is the identity at $c_1$, so recovery fails even with an unlimited budget. The exact missing lift is that of $a_1\to a_2$ from $c_1$.

Even surjectivity on middle states would not fix this example. Add an isolated bottom state $c_2$ representing $a_2$. The correct target now has a representative, but no path from $c_1$ reaches it.

[Towers/Counterexample.agda](Towers/Counterexample.agda) checks an even smaller variant on two states. The bottom preorder permits $0\to1$ and the middle preorder also permits $1\to0$. Every bottom state is lower-observable; only $0$ is upper-observable. Both simplicity predicates accept every arrow. After $0\to1$, composite recovery requires a bottom return to $0$. The Agda proof `composite-fails` eliminates both possible endpoints of the alleged recovery.

## Naming

Keep *observability* as the project-level concept. Use *safe-point recovery* and *safe path lifting* as the two obligations in a theorem or API. The first name records what an interruption handler must produce. The second makes the fixed source and prescribed abstract path explicit. For the unrestricted version, *path lifting* suffices. A bare “complete” leaves open whether the claim concerns states, endpoints, paths or whole runs.

## Review of the existing model

* [Laws.agda](Towers/Laws.agda) proves both unit laws and associativity. Simplicity belongs to the endpoint systems. In the older representation a constant-true identity test would overwrite the adjacent implementation’s test.
* `ImmediateProgress.proof` now requires a factorization of the supplied execution. See [the liveness results](climbing.md).
* `isObservable`, both simplicity predicates, and `Advancement.isAdvancing` take values in `Type`. Describing them as subsets would ordinarily require proposition-valued membership. The present types allow richer evidence, and the interpretation can depend on that evidence. The composition proofs preserve it.


## Relation to general spans

[Spans.agda](Towers/Spans.agda) maps an implementation to a span with the
interpretation on the left and the full inclusion on the right. The general
composite keeps a path between the two middle objects, and a dependent
path relating the two middle effects. The specialized composite makes the
middle objects agree by construction.

The comparison is an isomorphism of spans. `Bridge.embed` inserts the
reflexive match. Its inverse, `Bridge.project`, transports the upper
observability witness along the middle path and keeps the lower arrow.
`Bridge.comparisonMapIso` proves that both composites are identity span
maps, including their two commuting paths.

The proof of `total-compose` uses `covers₁` to choose a preimage in the
general composite. It sends that preimage back along the inverse span map
and uses the first leg triangle to identify its abstract meaning.
For `cofull-compose`, `lifts₁` chooses a pair of matching arrows. The
lower arrow gives the concrete lift, and the match proves that it
has the required interpretation. Both proofs use the chosen witnesses.

At fixed apex levels the span maps form a wild category. The
[horizontal composition functor](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Horizontal.agda)
preserves identities and satisfies interchange. The
[coherence proofs](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Coherence.agda)
establish naturality of the unitors and associator, the triangle, and
the pentagon without requiring the object types to be sets.
The [wild bicategory of spans](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Bicategory.agda) packages these laws.
[Towers.Category](Towers/Category.agda) uses it to construct
[categories of implementations](thesis.md#ordinary-categories-and-wild-bicategories).

### Chosen and truncated lifts

[Fullness](Towers/Fullness.agda) uses the same composition theorem
`lifts₂` twice. With `split`, each fiber supplies a chosen preimage.
With `mere`, the fiber is propositionally truncated. The analogous
left-leg theorem `lifts₁` supplies the chosen effects for cofullness.

For three spans, `covers-assoc` and `lifts-assoc` in
[Span.Split](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Split.agda)
both hold by `refl`. Applying the associator to a chosen object or effect
gives the other bracketing's choice, including the equation in its fiber.
For effects, [Towers.Split](Towers/Split.agda) also requires preservation
by all comparisons in the bicategory. [Towers.Strong](Towers/Strong.agda)
adds actions on state marks, so comparisons also preserve the chosen
representatives. Neither operation requires a functorial section.

The [equivalence for marked spans](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Marked/Equivalence.agda)
uses a marked representative over each state and uniqueness in that
marked fiber. For a fixed span map, `actions` identifies an action on
marks with a path in each target fiber preserving the representative
and its meaning. Evaluation on the chosen marks determines the action
everywhere. Conversely, transporting target marks back along those
paths gives the values to extend. The two round trips retain the span
map, even when states have higher paths.

### Functorial sections

A section chooses a representation of every abstract state and a lift
of every transition between the chosen representations. Those choices
must respect identities, composition and all equations between transitions.
[Towers.Sections](Towers/Sections.agda) transports the composite section
along the inverse comparison with the path pullback. The forward map
recovers it, including the path witnessing the section law.

A section implies totality. Cofullness asks for lifts between *arbitrary*
representatives. A discrete two-object category over the terminal category
has a section but no arrow between its distinct objects. If the left leg
is an embedding on objects, `fullFromSection` transports the chosen lifts
to any prescribed pair of representatives.

In the [grid example](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Section/Examples.agda),
the pullback of two free loops over the terminal category has transitions
in ℕ × ℕ with componentwise addition. Annotating each step with an empty
word gives a section. Assigning distinct letters to east and north cannot
extend to a functor, since the two orders around a square agree in the grid.

The [wild bicategory of sectioned spans](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Section/Bicategory.agda)
presents each section with marks on states and effects. A comparison
maps marks. The [comparison equivalence](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span/Section/Equivalence.agda)
proves that, over a fixed span map, this is exactly a path identifying
the two choices of functor together with a square relating their section
laws. Both round trips preserve the underlying span map. The proof works
for arbitrary markings and allows higher paths between states.

The key observation is that the action on marks is determined by its
values on chosen representatives. Changing the presentation gives an
isomorphism over the identity span map. In particular, the pair of marks
used by composition and the canonical marking of the composite give
isomorphic 1-cells. `Towers.Sections.pairedComparison` uses this
isomorphism to target the bicategorical composite directly.

When apex objects form sets, `SetSectionedSpans` uses the propositional
restriction directly.

## Checking the proofs

With Agda 2.8.0, register the two `.agda-lib` files at these revisions.

| Library | Git revision |
| --- | --- |
| agda/cubical | [`92166033326aa59800a580b428125f3c654b5e45`](https://github.com/agda/cubical/tree/92166033326aa59800a580b428125f3c654b5e45) |
| fare-patches/cubical-categorical-logic | [`8bb835778f133d4854a1f79f2807b2196e6472fc`](https://github.com/fare-patches/cubical-categorical-logic/tree/8bb835778f133d4854a1f79f2807b2196e6472fc) |

The fork builds [span composition](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Span.agda) on a [path pullback](https://github.com/fare-patches/cubical-categorical-logic/blob/8bb835778f133d4854a1f79f2807b2196e6472fc/Cubical/Categories/Limits/Pullback/Path.agda).
In [Towers.Spans](Towers/Spans.agda), `Bridge.embed` uses the universal property
to map the specialized composite into that pullback. `Bridge.comparison-law`
recovers both legs and the chosen path between the middle functors.

Run the complete development from the repository root.

```sh
agda -W error Towers/Everything.agda
```
