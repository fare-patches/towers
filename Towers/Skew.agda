{-
  Observability composes. So does Realizability. Two adjacent layers
  can each keep their own budget for the extra work needed to stop.

  In observabilityCompose, observe the machine first, then the bytecode.
  The machine can stay put while the upper layer finishes observing.
  The composite observation point records the extra bytecode work.

  In realizabilityCompose, realize the source request in bytecode first,
  then realize the bytecode in machine code. The composite realization
  point records how far the lower layer advanced beyond that request.

  For example, suppose the source says x := x + 1 followed by y := x + 2.
  The first statement ends with STORE x and the second starts with LOAD x.
  The upper layer exposes the source state between those instructions.
  The lower layer compiles them into one block with crossing points only
  at its entry and exit.

  To observe, pause the machine at block entry. Recover the bytecode
  state just before STORE x and execute STORE x in the interpreter.
  We can now report the source state with x updated and y unchanged.

  To resume, realize that source state just before LOAD x. Execute
  LOAD x in the interpreter and install the resulting machine state
  at block exit. The machine skipped the block. The interpreter did
  its work. STORE x was observation slack and LOAD x realization slack.

  Both operations use the same bridge. Experiments.Independent.Pair
  considers what happens if the two journeys have different bridges.
-}
module Towers.Skew where

-- A single bridge supplies all four kinds of transition.
open import Towers.Skew.Base public
open import Towers.Skew.Composition public
open import Towers.Skew.Comparison public using (module Exact)

-- How far must we advance to reach a crossing point? What information
-- can we recover if we keep that advance?
open import Towers.Skew.Slack public
open import Towers.Skew.Totality public
open import Towers.Skew.Slack.Span public
open import Towers.Skew.Slack.Properties public

-- What can we reconstruct from a run from R to O?
open import Towers.Skew.Interpretability public
