# Naming in Towers

## Entry points

* [`Implementation A C`](Towers/Implementation.agda)
  a simple notion of Implementation of an abstract computation `A` (above)
  using a concrete computation `C` (below), encoded as a single span of functors
  for both observations (going up) and realizations (going down).
* [`SkewImplementation A C`](Towers/Skew/Base.agda)
  a more elaborate notion of implementation uses separate spans for going up and down,
  with a skew, that works when composing layers of implementation for which observations
  (respectively realizations) do not align through the composition.

## Principles

Follow Cubical's [naming guide](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/NAMING.md)
and [module guidelines](https://github.com/agda/cubical/blob/cd2edd6d92eab909f2dec4d5804044cc41b405cd/CONTRIBUTING.md).

* When the domain or codomain of an implementation, call a category a **computation**,
  its objects **states** and its morphisms **transitions**.
* Use camelCase. CapitalizeTypes, start terms and lemmas with lowercase,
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
  to familiar or published mathematics. Explain witnesses and variables where introduced.
  Keep equations concise. Cite prior work by key from [towers.bib](towers.bib).

## Potential Homonymy Pitfalls

* **Totality** here for implementations means every abstract state has a representative.
  In computability theory, a total computable function halts on every input.
* **Soundness** here for implementations means the concrete span legs are full embeddings.
  In logic, soundness means that derivability implies semantic consequence.
* **Realizability** here for implementations means being able to find a concrete state
  through which to prolong and and implement an abstract computation.
  In logic it concerns computational evidence for formulas.
* **Observability** here for implementations means being able to find an abstract state
  through which to prolong and recover the meaning of a concrete computation.
  In control theory, it concerns inferring the initial state from inputs and outputs over time.
* **Liveness** concerns eventual progress.
  In compiler analysis it concerns future use of a value.
* **Convertibility** changes representation while preserving meaning.
  In rewrite systems, β-convertibility allows reduction in either direction.
