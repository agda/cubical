{- The modality of mere propositions. -}
module Cubical.Modalities.Instances.PropositionalTruncation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Modalities.Modality
import Cubical.HITs.PropositionalTruncation as PT

open Modality

propTruncModality : ∀ {ℓ} → Modality ℓ
propTruncModality .isModal = isProp
propTruncModality .isPropIsModal = isPropIsProp
propTruncModality .◯ = PT.∥_∥₁
propTruncModality .◯-isModal = PT.squash₁
propTruncModality .η = PT.∣_∣₁
propTruncModality .◯-elim = PT.elim
propTruncModality .◯-elim-β _ _ _ = refl
propTruncModality .◯-=-isModal = isProp→isSet PT.squash₁
