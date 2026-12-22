{-
  Observability composes. So does Realizability. Two adjacent layers
  can each keep their own budget for the extra work needed to stop.

  In observabilityCompose, observe the machine first, then the bytecode.
  The machine can stay put while the upper layer finishes observing.
  The composite observation point records the extra bytecode work.

  In realizabilityCompose, realize the source request in bytecode first,
  then realize the bytecode in machine code. The composite realization
  point records how far the lower layer advanced beyond that request.

  A compiler can fuse two source operations into one block.
  Suppose the bytecode boundary between them lies inside the
  block, where the machine offers no crossing. To observe there,
  start at block entry and execute the first part in bytecode.
  To resume there, execute the remaining bytecode and install
  the machine state at block exit. Each direction has its own
  budget for the bytecode it executes.

  This works only if the chosen crossings and the runs between
  them account for the effects of the block in both directions.
-}
module Towers.Skew where

-- A single bridge supplies all four kinds of transition.
open import Towers.Skew.Base public
open import Towers.Skew.Composition public
open import Towers.Skew.Comparison public using (module Exact)

-- How far must we advance to reach a crossing point? What information
-- can we recover if we keep that advance?
open import Towers.Skew.Totality public
open import Towers.Skew.Slack.Span public
open import Towers.Skew.Slack.Properties public

-- How do the slack policy and the endpoints affect what we
-- can recover from a machine run?
open import Towers.Skew.Interpretability public
