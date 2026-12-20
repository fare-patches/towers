{-
  A tower can execute a program and report its behavior even when adjacent
  layers reach their checkpoints at different times.

  For example, a debugger may need the runtime to advance to a safe
  point before it can inspect a source variable.

  This module collects the two spans, their comma composition and the
  properties of the translations between their witnesses.
-}
module Towers.Skew where

open import Towers.Skew.Base public
open import Towers.Skew.Soundness public
open import Towers.Skew.Lag public
open import Towers.Skew.Totality public
open import Towers.Skew.Prefix public
open import Towers.Skew.Resumption public
open import Towers.Skew.Excursion public
open import Towers.Skew.Excursion.Properties public
open import Towers.Skew.Transposition public
open import Towers.Skew.AlignedAdjunction public
open import Towers.Skew.Interpretation public
open import Towers.Skew.Graphs public
open import Towers.Skew.Composition public
open import Towers.Skew.Budget public
open import Towers.Skew.AdjunctionComposition public
open import Towers.Skew.Forward public
open import Towers.Skew.EffectMeaning public
open import Towers.Skew.Discrepancy public
open import Towers.Skew.Residual public
open import Towers.Skew.Alignment public
open import Towers.Skew.Switch public
open import Towers.Skew.Laws public
open import Towers.Skew.Unitors public
