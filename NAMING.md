# Naming in Towers

## Entry points

* [`StraightImplementation A C`](Towers/Straight/Base.agda)
  a simple notion of Implementation of an **abstract** computation `A` (notionally above)
  using a **concrete** computation `C` (notionally below), encoded as a single span of functors
  for both observations (going up) and realizations (going down),
  with a **bridge** `B` in the middle as the apex of the span.
* [`SkewImplementation A C`](Towers/Skew/Base.agda)
  selects realization and observation points as subspans `R` and `O` embedded in bridge `B`,
  forming a co-span with `B` as its apex.
  Instead of instant reversible observations and realizations,
  there is now **slack** always going forward between an observation point and its interpretation
  (or between a realization point and its implementation).

## Principles

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).

* When the domain or codomain of an implementation, call a category a **computation**,
  its objects **states** and its morphisms **transitions**. Use **transition**
  even for a composite. Distinct sequences can have the same composite.
* Call a state where we can switch levels a **safe point** when you can reversibly
  observe things both ways (in the simple implementation paradigm), but **crossing point**
  in general in the skew implementation paradigm where there is no such reversibility.
  **observation point** and **realization point** if the bridge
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
