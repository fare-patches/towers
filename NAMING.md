# Naming in Towers

## Entry points

* [`Implementation A C`](Towers/Implementation.agda)
  a simple notion of Implementation of an abstract computation `A` (notionally above)
  using a concrete computation `C` (notionally below), encoded as a single span of functors
  for both observations (going up) and realizations (going down).
* [`SkewImplementation A C`](Towers/Skew/Base.agda)
  selects realization and observation safe points in a common history.
  They can differ when adjacent layers switch at different points.
  A [CrossingPair](Towers/Skew/Pair.agda) describes just the two spans.

## Notation for skew implementations

Write `I` for the whole implementation. Its category of **witnesses**
`W` is also its **waist**, the common apex of the span `A ← W → C`
and the cospan `O → W ← R`. When comparing implementations, write
$W_I$, $O_I$, $R_I$, $\varphi_I$ and $j_I$ for the parts of $I$.

When each leg of the cospan is injective on objects, this is a
*pairwise embedding*. The observation and realization functors into
$A \times C$ are then *$W$-interleaved* in the sense of
[Bubenik, de Silva and Scott, §§2.7 and 4.2](https://arxiv.org/abs/1707.06288).
Their common extension sends each witnessed run to its abstract and
concrete transitions. Towers also allows several names of the same
kind for one witness.

## Principles

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).

* When the domain or codomain of an implementation, call a category a **computation**,
  its objects **states** and its morphisms **transitions**. Use **transition**
  even for a composite. Distinct sequences can have the same composite.
* Call a state where we can switch levels a **safe point**. Specify
  **safe point for observation** or **safe point for realization** when
  the distinction matters. A witness relates states at the two levels.
* Use camelCase. CapitalizeTypes, start terms and lemmas with lowercase,
  and prefix propositional properties with `is`. For existence properties,
  distinguish mere existence (`isTotal`) from choices (`SplitTotal`).
  For lifts, use `StrongRealizability` for choices and `isStronglyRealizable` for existence.
* Reserve `Strong` for a property that implies the ordinary one.
  Use `Preserving` when comparisons must respect chosen witnesses.
* Keep shared proofs with their subject. Put theorems needing extra imports
  in `Properties`. Reserve public imports for re-export modules.

See [Writing in Towers](WRITING.md) for how to explain a construction.

## Potential Homonymy Pitfalls

* **Totality** here for implementations means every abstract state has a representative.
  In computability theory, a total computable function halts on every input.
* **Realizability** here for implementations means being able to find a concrete state
  through which to prolong and implement an abstract computation.
  In logic it concerns computational evidence for formulas.
* **Observability** here for implementations means being able to find an abstract state
  through which to prolong and recover the meaning of a concrete computation.
  In control theory, it concerns inferring the initial state from inputs and outputs over time.
* **Liveness** here for implementations means they will show eventual progress.
  In compiler analysis it concerns future use of a value.
* **Convertibility** here means you can change how an abstract state is realized
  while preserving the meaning of the computation so far.
  In rewrite systems, β-convertibility allows reduction in either direction.
