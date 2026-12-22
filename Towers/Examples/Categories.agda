{-
  These examples check that the composition laws suffice to build
  categories. No particular combination here has a privileged role
  in practice. An application chooses its own mix of properties,
  extra data and requirements on comparisons.

  For example, two debuggers may both require bounded observability
  and strong realizability. One may need comparisons to preserve a mapping
  from machine states to source locations. The other may reconstruct
  that mapping after migration. Even with the same properties and
  data, they need different notions of comparison.

  Pairing decorations with _×ᴰ_ combines their identity and composition
  laws. In TotalLocallyTotalCategory, changing the chosen representatives
  or lifts leaves the morphism unchanged by Forgetful.forgetWitnesses.

  In PreservingLocallyTotalCategory, comparisons preserve the chosen
  lifts between fixed endpoints. PreservingTotalLocallyTotalCategory
  also requires them to preserve the chosen state representatives.
  In both cases the quotient uses comparisons invertible under those
  requirements. The lifts themselves need not respect composition.
-}
module Towers.Examples.Categories where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Span.Bicategory using (Spans)
import Cubical.Categories.Span.Split as L
open import Cubical.Categories.Span.Choices using (SpansWithChoices)
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.Homotopy
open import Towers.Category using (module Forgetful)
open import Towers.Interpretability.Properties using (interpretabilityDecoration)
open import Cubical.Categories.Span.Relation using (SplitLeftTotal; module TotalityLaws)
open import Cubical.Modalities.Family using (identityFamily)
open import Towers.Test using (SimpleComputation)
open import Towers.Observation.Composition
  using (observableAndStronglyRealizableDecoration)

module _ {ℓ : Level} where
  -- Interpretability is a proposition. Forgetful and preserving comparisons
  -- therefore coincide on interpretable implementations.
  InterpretableBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  InterpretableBicategory =
    Forgetful.bicategory interpretabilityDecoration

  InterpretableCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  InterpretableCategory =
    homotopyCategory InterpretableBicategory

  -- Comparisons may ignore the chosen recoveries and lifts.
  ObservableAndStronglyRealizableBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  ObservableAndStronglyRealizableBicategory =
    decorated (Spans ℓ ℓ) SimpleComputation.base observableAndStronglyRealizableDecoration

  ObservableAndStronglyRealizableCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  ObservableAndStronglyRealizableCategory =
    homotopyCategory ObservableAndStronglyRealizableBicategory

  private
    open TotalityLaws identityFamily
    -- Choose a representative for each abstract state. Only this
    -- example combines these choices with the library's chosen lifts.
    representatives : Decoration (Spans ℓ ℓ) (λ X → X) (λ _ _ → SplitLeftTotal)
    representatives .Decoration.id₁ᴰ A = leftTotalId {A = A}
    representatives .Decoration.comp₁ᴰ _ _ _ {U} {L} = leftTotalCompose U L

  TotalLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  TotalLocallyTotalBicategory =
    Forgetful.bicategory (representatives ×ᴰ L.liftsDecoration)

  TotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  TotalLocallyTotalCategory =
    homotopyCategory TotalLocallyTotalBicategory

  PreservingLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  PreservingLocallyTotalBicategory =
    L.SplitSpans {ℓ} {ℓ}

  PreservingLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  PreservingLocallyTotalCategory =
    homotopyCategory PreservingLocallyTotalBicategory

  PreservingTotalLocallyTotalBicategory :
    WildBicategory (ℓ-suc ℓ) (ℓ-suc ℓ) ℓ
  PreservingTotalLocallyTotalBicategory =
    SpansWithChoices {ℓ} {ℓ}

  PreservingTotalLocallyTotalCategory : Category (ℓ-suc ℓ) (ℓ-suc ℓ)
  PreservingTotalLocallyTotalCategory =
    homotopyCategory PreservingTotalLocallyTotalBicategory
