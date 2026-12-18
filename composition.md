# When observability composes

An observable implementation can always bring an interrupted computation to one of its own safe points. At that point the machine may still be halfway through an operation of the language above it. To finish the upper operation, the lower implementation must realize the particular continuation chosen by the upper implementation, starting at the concrete state where it just stopped.

This note states the argument for categories of transitions and partial interpretations. It develops the argument in François-René Rideau, [The Semantics of Reflective Systems](https://fare.tunes.org/tmp/phd/thesis.pdf), §§3.2.2 and 3.2.5. The formal statements are `Composition.observable-compose` and `Composition.complete-compose` in [Towers/Spans.agda](Towers/Spans.agda).

## Model

Write the lower implementation as $A \xleftarrow{F} O \xrightarrow{j} C$.
The apex $O$ and the two functors are independent data. A witness that
$c$ is observable consists of $x$ in $O$ and a path from $j(x)$ to $c$.
Soundness makes these witnesses unique and $j$ fully faithful.
Neither composition theorem below requires soundness.
The upper implementation $P \xleftarrow{G} U \xrightarrow{i} A$ composes
with it by pullback $U \times_A O$. A lower transition appears in the
pullback with an upper transition matching its interpretation.

Each completeness or observability claim specifies which transitions count as simple. Write $S_C$ for lower concrete simplicity and $S_P$ for upper abstract simplicity. At the shared middle level, distinguish $S_M^U$ (upper concrete) and $S_M^L$ (lower abstract). The sufficient hypotheses for the conjunction are

1. $S_M^U(u) \to S_M^L(u)$ for each middle arrow $u$ (`MiddleCompatible`).
2. Two composable $S_C$ arrows have $S_C$ composite (`BottomClosed`).

Using the same wide subcategory at each interface is one way to satisfy the hypotheses. The proofs below require neither identity closure nor proof irrelevance. The lifting and recovery properties supply actual witnesses.

* **Observability (safe-point recovery).** Start at $o$ in $O$ and take a
  concrete prefix $f:j(o)\to x$. Find a transition $h:o\to y$ in $O$ and a
  simple suffix $s:x\to j(y)$ satisfying $j(h)=s\circ f$. The equation
  makes the whole recovered execution interpretable. An observable endpoint
  alone suffices when $j$ supplies lifts between fixed endpoints.
* **Completeness on simple transitions.** For each $o$ in $O$ and each
  $u:F(o)\to a$ satisfying $S_M^L$, find $k:o\to y$ in $O$ with $j(k)$
  simple and $F(k)=u$. The endpoint and the lift may depend on $o$.

## Composition theorem

If both layers have observability and completeness with compatible middle
tests and composition-closed bottom simplicity, their composite has both
properties. Start at $(b,o)$ in the pullback. We suppress transport along
the matching path $i(b)=F(o)$ in the following argument.

**Recovery.** Interrupt after a concrete prefix $f:j(o)\to x$.

1. Lower recovery yields a simple $s:x\to j(y)$ and $h:o\to y$ with
   $j(h)=s\circ f$. The interpretation $F(h)$ is a middle prefix.
2. Upper recovery yields a simple $u:F(y)\to i(d)$ and $v:b\to d$ with
   $i(v)=u\circ F(h)$. The middle compatibility hypothesis makes $u$
   eligible for lower lifting.
3. Lower lifting at **$y$** yields $k:y\to w$ with $F(k)=u$ and $j(k)$
   simple. Thus $j(k)\circ s$ is simple. The transition $(v,k\circ h)$
   belongs to the pullback because $i(v)=F(k\circ h)$. Its concrete
   effect is $j(k)\circ s\circ f$.

**Lifting.** Given a simple top transition starting at $G(b)$, lift it
through $G$ from $b$. The result $v$ has simple middle effect $i(v)$.
Lift that effect through $F$ from $o$ to get $k$. The pair $(v,k)$ has
the requested interpretation and simple concrete effect $j(k)$.

Only lower lifting is used for composite recovery. Upper lifting enters when proving composite lifting, which lets the argument iterate up a finite tower.

A pullback state includes a path between middle states. `liftAlong` and
`extendAlong` use path induction to start a lift or extension across that
path. The two resulting transitions must match along the paths at both
endpoints. `stitch` combines a change of source and a change of target
into the required dependent path. This retains the choice of representatives
even when states have higher paths.

## If “simple” means bounded

For separate parameters it suffices that upper recovery outputs middle suffixes accepted by lower lifting, and that concatenating the two bottom suffixes fits the composite recovery parameter. Likewise upper lifts must land in the domain of lower lifting. This formulation also works for fixed length budgets, which generally fail closure under concatenation.

`_I⋆_` composes implementations independently of budgets. The theorem
`observable-compose` uses a single composition-closed bottom test. A bound
that grows under composition needs a corresponding bound on the result. For example, take additive path length and monotone bounds. Let lower and upper recovery cost at most $r_L$ and $r_U$ steps in their respective concrete machines. Suppose lifting a simple middle transition of length at most $n$ costs at most $L(n)$ bottom steps, and lifting a simple top transition of length at most $n$ costs at most $U(n)$ middle steps. Provided the domains include the bounds used, composite recovery costs at most $r_L+L(r_U)$ and composite lifting costs at most $L(U(n))$. The interrupted prefix is already executed and contributes nothing to the recovery budget.

## A finite counterexample

Take the following directed graphs, their free path categories, and all paths as simple.

| Level | Generating edges | Interpretation |
|---|---|---|
| Top | A single state $p$ | |
| Middle | $a_0\to a_1\to a_2$ | The full subcategory on $a_0,a_2$ maps to $p$ and its identity |
| Bottom | $c_0\to c_1$ | Every state and path is observable. The edge maps to $a_0\to a_1$ |

Lower recovery always chooses the identity suffix. In the middle, the only interruption needing a nonidentity suffix is at $a_1$, where $a_1\to a_2$ suffices. In the composite only $c_0$ is observable. After $c_0\to c_1$ the only available suffix is the identity at $c_1$, so recovery fails even with an unlimited budget. The exact missing lift is that of $a_1\to a_2$ from $c_1$.

Even surjectivity on middle states would not fix this example. Add an isolated bottom state $c_2$ representing $a_2$. The correct target now has a representative, but no path from $c_1$ reaches it.

[Towers/Counterexample.agda](Towers/Counterexample.agda) checks an even smaller variant on two states. The bottom preorder permits $0\to1$ and the middle preorder also permits $1\to0$. Every bottom state is lower-observable; only $0$ is upper-observable. Both layers admit unrestricted recovery. The same upper implementation fails if recovery must stay at the interrupted state (`upper-fails-stay`). After $0\to1$, composite recovery requires a bottom return to $0$. The Agda proof `composite-fails` eliminates both possible endpoints of the alleged recovery.

## Terminology

[Observability](NAMING.md) requires recovery by a simple transition.
Completeness lifts a requested simple transition from a fixed source.
The earlier term “safe” refers to the simplicity test in these arguments.

## Review of the existing model

* The library's [Span.Properties](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Properties.agda) proves both unit laws and associativity. The laws require no simplicity tests. [Suffix.agda](Towers/Suffix.agda) fixes a test on each `SimpleSystem` when a category needs matching tests.
* `IsBoundedlyLive` now requires a factorization of the supplied execution. See [the liveness results](climbing.md).
* `ObservationWitness`, both simplicity predicates, and `Progress.isProgress` take values in `Type`. Describing them as subsets would ordinarily require proposition-valued membership. The present types allow richer evidence, and the interpretation can depend on that evidence. The composition proofs preserve it.


## Composition and comparisons

`_I⋆_` is the library's `composeSpan`. A composite transition consists of
an upper transition, a lower transition, and the dependent path matching
their middle effects. The outer functors give its abstract and concrete
effects. Totality and local totality use the library's `covers₁` and
`lifts₁` directly.

At fixed apex levels the span maps form a wild category. The
[horizontal composition functor](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Horizontal.agda)
preserves identities and satisfies interchange. The
[coherence proofs](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Coherence.agda)
establish naturality of the unitors and associator, the triangle, and
the pentagon without requiring the object types to be sets.
The [wild bicategory of spans](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Bicategory.agda) packages these laws.
[Towers.Category](Towers/Category.agda) uses it to construct
[categories of implementations](thesis.md#ordinary-categories-and-wild-bicategories).

### Chosen and truncated lifts

[Structural](Towers/Structural.agda) proves identity and composition
once per property in `Modal D`. On states it uses `covers₁` for totality
and `covers₂` for surjectivity. On transitions it uses `lifts₁` for local
totality and `lifts₂` for fullness. Instantiating `D` with `mere` gives the
`Is…` predicates with pointwise truncated fibers. Instantiating it with
`split` gives the `Split…` predicates with chosen preimages.

The [grid example](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Split/Examples.agda)
shows why chosen lifts need not respect composition. East and north
commute on the grid. Recording them as distinct letters in a word
breaks that equation.

For three spans, `covers-assoc` and `lifts-assoc` in
[Span.Split](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Split.agda)
both hold by `refl`. Applying the associator to a chosen object or effect
gives the other bracketing's choice, including the equation in its fiber.
For effects, [Towers.Split](Towers/Split.agda) also requires preservation
by all comparisons in the bicategory. [Towers.TotalLocallyTotal](Towers/TotalLocallyTotal.agda)
adds actions on state marks, so comparisons also preserve the chosen
representatives.

The [equivalence for marked spans](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span/Marked/Equivalence.agda)
uses a marked representative over each state and uniqueness in that
marked fiber. For a fixed span map, `actions` identifies an action on
marks with a path in each target fiber preserving the representative
and its meaning. Evaluation on the chosen marks determines the action
everywhere. Conversely, transporting target marks back along those
paths gives the values to extend. The two round trips retain the span
map, even when states have higher paths.

## Checking the proofs

With Agda 2.8.0, register the two `.agda-lib` files at these revisions.

| Library | Git revision |
| --- | --- |
| agda/cubical | [`92166033326aa59800a580b428125f3c654b5e45`](https://github.com/agda/cubical/tree/92166033326aa59800a580b428125f3c654b5e45) |
| fare-patches/cubical-categorical-logic | [`c1a6ebe6e9d4ac852bf09d54419aa4c55d973586`](https://github.com/fare-patches/cubical-categorical-logic/tree/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586) |

The fork builds [span composition](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Span.agda) on a [path pullback](https://github.com/fare-patches/cubical-categorical-logic/blob/c1a6ebe6e9d4ac852bf09d54419aa4c55d973586/Cubical/Categories/Limits/Pullback/Path.agda).

Run the complete development from the repository root.

```sh
make check
```
