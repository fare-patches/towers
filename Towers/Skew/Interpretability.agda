{-
  Fix the realization, the observation and the concrete transition
  between them. Interpretability says there is a transition in the
  implementation's history accounting for that execution, and all
  such transitions agree on what happened abstractly.

  If a service ends up idle after sending a receipt, its history
  must settle whether it sent one receipt or two. Two witnesses may
  still group the machine writes differently. Faithful interpretability
  also settles that choice. Strong interpretability recovers the
  endpoints and constrains the possible slack as well.

  For an aligned implementation both kinds of safe point use the
  original span. The comparisons below check all three guarantees
  against the aligned definitions. ForPair handles the more general
  question of testing an independently supplied correspondence.
-}
module Towers.Skew.Interpretability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Towers.Implementation
open import Towers.Test using (Test)
open import Towers.Skew.Base
open import Towers.Skew.Slack using (identitySlack)
import Towers.Interpretability as Aligned
import Towers.Skew.Interpretability.ForPair as Pair
import Towers.Skew.Interpretability.Aligned as Compare
import Towers.Skew.Interpretability.Strong as Strong
open Strong public using
  (includePointFullyFaithful; atPointInjective
  ; uniqueEndpoints→fullEmbedding; strong→includePointFullEmbedding)

module _ {ℓ} {A C : Computation {ℓ}} (I : SkewImplementation A C) where
  -- Some history arrow explains the concrete run from r to o.
  -- The proof hides the arrow. To record a chosen account, obtain
  -- an actual Answer as in Towers.Trips. See HerlihyWing1990 §2.2.
  WeakInterpretability = Pair.WeakInterpretability (crossings I) (correspondence I)
  -- If two history arrows explain the same run with the same endpoints,
  -- they report the same abstract effect. Agreement alone allows no answers.
  Agreement = Pair.Agreement (crossings I) (correspondence I)
  -- Determinate interpretation recovers the abstract effect from the
  -- run and its endpoints. A receipt count can be recoverable even
  -- when the grouping of writes into receipts is ambiguous.
  Interpretability = Pair.Interpretability (crossings I) (correspondence I)
  -- Compute that common effect without selecting a history arrow.
  interpret = Pair.interpret (crossings I) (correspondence I)
  -- A previously saved answer has exactly the effect we recompute.
  interpretAgrees = Pair.interpretAgrees (crossings I) (correspondence I)
  -- The run and both endpoint witnesses also determine the history
  -- arrow. We can reconstruct the grouping instead of logging it.
  FaithfulInterpretability = Pair.FaithfulInterpretability (crossings I) (correspondence I)
  -- Keep the guarantee about the effect alone.
  faithful→ordinary = Pair.faithful→ordinary (crossings I) (correspondence I)

  -- At known safe points we can also recover the endpoint witnesses.
  -- The two tests allow at most one slack choice in each direction.
  -- This concerns reconstruction. Keeping an earlier decision as a
  -- run grows is a separate requirement (Golab2011).
  StrongInterpretability : Test C → Test C → Type ℓ
  StrongInterpretability = Strong.StrongInterpretability (crossings I) (correspondence I)

module _ {ℓ} {A C : Computation {ℓ}} (I : Implementation A C) where
  alignedInterpretability : Aligned.Interpretability I ≃ Interpretability (aligned I)
  alignedInterpretability = Compare.alignedInterpretability I

  alignedFaithfulInterpretability :
    Aligned.FaithfulInterpretability I ≃ FaithfulInterpretability (aligned I)
  alignedFaithfulInterpretability = Compare.alignedFaithfulInterpretability I

  alignedStrongInterpretability : Aligned.StrongInterpretability I ≃
    StrongInterpretability (aligned I) (identitySlack C) (identitySlack C)
  alignedStrongInterpretability = Strong.alignedStrongInterpretability I
