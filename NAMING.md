# Naming in Towers

## Entry points

* [`StraightImplementation A C`](Towers/Straight/Base.agda)
  implements an **abstract** computation `A` (notionally above)
  using a **concrete** computation `C` (notionally below), encoded as a single span of functors
  for both observations (going up) and realizations (going down),
  with a **bridge** `B` in the middle as the apex of the span.
* [`SkewImplementation A C`](Towers/Skew/Base.agda)
  selects realization and observation points as fully faithful subspans `R` and `O` of bridge `B`,
  forming a co-span with `B` as its apex.
  **Slack** is a forward transition in the abstract, concrete or intermediate
  computation. When composing implementations, the composite bridge records
  the intermediate slack.

## Principles

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).

* When the domain or codomain of an implementation, call a category a **computation**,
  its objects **states** and its morphisms **transitions**. Use **transition**
  even for a composite. Distinct sequences can have the same composite.
* Call a state where we can switch levels a **safe point** when you can reversibly
  observe things both ways (in the straight implementation paradigm), but **crossing point**
  in general in the skew implementation paradigm where there is no such reversibility.
  Use **observation point** and **realization point** when the distinction matters.
  A witness relates states at the two levels.
* In the journey view, `Destinations` and `Origins` match a given state exactly.
  `Departures` includes the transition to a crossing point.
  In the implementation view, use `Realizations` and `Observations` for exact
  matches and `NextRealization` and `NextObservation` when allowing slack.
  “Next” needn't mean earliest.
* Use camelCase. CapitalizeTypes, start terms and lemmas with lowercase,
  and prefix propositional properties with `is`. For existence properties,
  distinguish mere existence (`isTotal`) from choices (`SplitTotal`).
  For lifts, use `StrongRealizability` for choices and `isStronglyRealizable` for existence.
* For identity and composition theorems, use the property name starting with
  lowercase, followed by `Id` or `Compose`, e.g. `interpretabilityId` and
  `observabilityCompose`.
* Always say whether and when `Strong` properties do or don't imply the ordinary one,
  or `Weak` properties are or aren't implied by it.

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
