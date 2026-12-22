{-
  The main soundness property of an implementation is some form of Interpretability:
  Every sequence of observable effects from executing the concrete computation
  (inputs, outputs, printouts, packets emitted or received, missiles launched, etc.)
  must be interpretable as a valid effect that could have been observed
  had the abstract computation been running "directly".

  There are many different variants of Interpretability, that different users
  may be interested in depending on their application, with no one-size-fits-all.
  These variants come in different strengths, sometimes incomparable,
  with the usual tradeoff that stronger guarantees tend to cost more.

  WeakInterpretability means that given initial and final bridge states,
  there always exists some explanation of how a concrete transition
  between their concrete states implements an abstract transition
  between their abstract states. But you can't see any details.

  Consider an abstract computation the specification of which being that
  it will draw the silhouette of a dancer that keeps spinning at constant speed,
  without specifying which way. A concrete computation could have the
  same output as in Nobuyuki Kayahara's famous optical illusion and call it a day.
  From your WeakInterpretability function, the bridge states and the concrete transaction,
  you might not be able to tell whether she was looking front left and spun a turn clockwise
  or looking back left and spun a turn counterclockwise. Your understanding of which way she
  turns might change as you keep watching, or disagree with that of other observers.
  Either reading is legitimate. The implementation itself needn't remember which is which,
  because you only asked for WeakInterpretability.

  With SplitWeakInterpretability, given the two bridge states and the concrete transition,
  you get a bridge transition explaining what you saw.
  Different choices of SplitWeakInterpretability may give different explanations.
  If you want to know later which one you got, you may have to remember it.
  And if you interpret the last frame of one clip differently
  when it becomes the first frame of the next, your two explanations needn't fit together.
  See Observability for how to carry the previous interpretation forward.

  With vanilla Interpretability, everyone who agrees on the initial and final bridge states
  agrees on what the concrete transition means.
  Assuming the abstract transition identifies which way the dancer spun,
  we can recover that direction.
  It's the variant of Interpretability that most people will want by default.

  With SplitInterpretability, you additionally get a transcript of the dance,
  includeing all abstract details, and any additional details the bridge records,.
  You can inspect that transcript or use it in other reflective computations.

  With FaithfulInterpretability, the concrete transition and the initial
  and final bridge states uniquely determine the bridge transition and
  hence the abstract transition. You can reconstruct both. In Agda,
  when a witness is unique we can recover it from the mere proof of its
  existence. Thus we need no separate SplitFaithfulInterpretability.

  With StrongInterpretability, you can reconstruct all that information
  from the concrete transition alone, provided both endpoints are safe
  points. You needn't even remember the initial and final bridge states.
  Again, we need no separate SplitStrongInterpretability.
-}
module Towers.Interpretability.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.Functor.Modal using (SplitFull)
open import Cubical.Categories.Span.Relation using (isLocallyLeftUnique)
open import Towers.Implementation

module _ {ℓ} where
  private variable
    A C : Computation {ℓ}

  -- A lift of a concrete transition is a bridge transition between the
  -- given bridge states that projects to it. Fullness says a lift exists.
  -- Compare the existence of a legal sequential account in HerlihyWing1990
  -- §2.2, subject there to real-time order.
  WeakInterpretability : Implementation A C → Type ℓ
  WeakInterpretability I = Functor.isFull (Implementation.concreteLeg I)

  -- Choose a lift for each input. The choice for a whole dance needn't
  -- agree with the composite of the choices for its parts.
  SplitWeakInterpretability : Implementation A C → Type ℓ
  SplitWeakInterpretability I = SplitFull (Implementation.concreteLeg I)

  -- All lifts agree on the abstract transition. Towers.Interpretation
  -- recovers it without choosing a lift and proves it respects composition.
  Interpretability : Implementation A C → Type ℓ
  Interpretability I = WeakInterpretability I × isLocallyLeftUnique I

  -- Choose a lift as well. Different transcripts must now describe
  -- the same abstract transition, though they can still differ in detail.
  SplitInterpretability : Implementation A C → Type ℓ
  SplitInterpretability I = SplitWeakInterpretability I × isLocallyLeftUnique I

  -- The lift itself is unique. Full faithfulness gives us its inverse
  -- on transitions for each pair of bridge states.
  FaithfulInterpretability : Implementation A C → Type ℓ
  FaithfulInterpretability I = Functor.isFullyFaithful (Implementation.concreteLeg I)

  -- A full embedding also lets us recover each state known to be in
  -- the image of the functor.
  FullEmbedding : Functor A C → Type ℓ
  FullEmbedding F = isEmbedding (Functor.F-ob F) × Functor.isFullyFaithful F

  -- We can recover the bridge states at both safe points. This gives
  -- a partial functor without deciding which concrete states are safe.
  -- See Skew.Interpretability.Strong.alignedStrongInterpretability
  -- for the correspondence with the skew case under identity slack.
  StrongInterpretability : Implementation A C → Type ℓ
  StrongInterpretability I = FullEmbedding (Implementation.concreteLeg I)
