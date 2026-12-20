# Naming in Towers

## Entry points

* [`Implementation A C`](Towers/Implementation.agda) implements an abstract
  computation `A` in a concrete computation `C` with one span.
* [`SkewImplementation A C`](Towers/Skew/Base.agda) uses separate spans
  for realization and observation.

## Principles

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).

* Call a category a **computation**, its objects **states** and its
  morphisms **transitions**.
* Use camel case. Capitalize types, start terms and lemmas with lowercase,
  and prefix propositional properties with `is`. For existence properties,
  distinguish mere existence (`isTotal`) from choices (`SplitTotal`).
  For lifts, use `Completeness` for choices and `isComplete` for existence.
* Reserve `Strong` for a property that implies the ordinary one.
  Use `Preserving` when comparisons must respect chosen witnesses.
* Write the upper layer first in `U I⋆ L`. Use `Upper`, `Lower`, `Composite`
  for property modules and `VU`, `VL`, `VC` for their views.
* Name combinations of properties `<Property>Category` or
  `<Property>Bicategory`. Use unit and counit where the adjunction is explicit.
* Keep shared proofs with their subject. Put theorems needing extra imports
  in `Properties`. Reserve public imports for re-export modules.
* Explain the computational problem, give a short example, then relate it
  to familiar mathematics. Explain witnesses and variables where introduced.
  Keep equations concise. Cite prior work by key from [towers.bib](towers.bib).

## Pitfalls

* **Direction.** In `SkewView`, φ points to the abstract computation
  and j to the concrete one. Left and right swap between the two spans.
* **Totality** means every abstract state is represented. It permits divergence.
* **Soundness** concerns the concrete embedding. **Type soundness** concerns
  whether well-typed programs can get stuck.
* **Progress preservation** concerns observable progress at both levels.
  **Subject reduction** concerns preservation of typing.
* **Completeness** concerns lifting transitions. Category theorists may expect
  existence of limits.
* **Realizability** allows an abstract overshoot. In logic it concerns
  computational evidence for formulas.
* **Observability** concerns interpreting a run after recovery. In control
  theory it concerns inferring the initial state.
* **Liveness** concerns eventual progress. In compiler analysis it concerns
  future use of a value.
* **Convertibility** changes representation while preserving meaning.
  β-convertibility allows reduction in either direction.
