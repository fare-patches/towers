{-
  How can we pause a machine, inspect the source computation and
  resume when adjacent implementations have different safe points?
  We can bridge the gap by advancing the middle computation.

  Consider three computations and two implementations.
  The upper layer implements source statements A in bytecode M.
  The lower layer implements that bytecode M in machine code C.

  Suppose the source says x := x + 1 followed by y := x + 2.
  The first statement ends with STORE x and the second starts
  with LOAD x. The upper layer exposes the source state between
  those instructions. The lower layer compiles them into one
  block with safe points only at its entry and exit.

  Observe. Pause the machine at block entry. The lower layer
  recovers the bytecode state just before STORE x. Execute STORE x
  in the bytecode interpreter. Now the upper layer can report the
  source state between statements, with x updated and y unchanged.

  Resume. The upper layer realizes that source state as a bytecode
  state just before LOAD x. Execute LOAD x in the interpreter.
  Now the lower layer can install the resulting machine state
  at block exit and resume there.

  The machine skipped the block. The interpreter did its work.
  STORE x was the observation slack and LOAD x the realization slack.

  The bridge records both kinds of safe point. See Skew.Pair for
  the separate question of what can be done with two independent
  journeys that have no common bridge.
-}
module Towers.Skew where

-- A single history supplies all four kinds of transition.
open import Towers.Skew.Crossings public
open import Towers.Skew.Composition public

-- How far must we advance to reach a safe point? What information
-- can we recover if we keep that advance?
open import Towers.Skew.Slack public
open import Towers.Skew.Totality public
open import Towers.Skew.Slack.Span public
open import Towers.Skew.Slack.Properties public

-- What can we reconstruct from a run between marked points?
open import Towers.Skew.Interpretability public
