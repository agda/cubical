{-
  A family of modalities with elimination into reflected types at
  other levels. Ordinary Modality.◯-rec stays in a single universe.
-}
module Cubical.Modalities.Family where

open import Cubical.Foundations.Prelude
open import Cubical.Modalities.Modality
open import Cubical.Modalities.Instances.Identity
open import Cubical.Modalities.Instances.PropositionalTruncation
import Cubical.HITs.PropositionalTruncation as PT

open Modality

record ModalFamily : Typeω where
  no-eta-equality
  field
    modalityAt : ∀ {ℓ} → Modality ℓ
    bind : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} →
      ◯ modalityAt X → (X → ◯ modalityAt Y) → ◯ modalityAt Y
    bindη : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'}
      (x : X) (f : X → ◯ modalityAt Y) → bind (η modalityAt x) f ≡ f x

  fmap : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} →
    (X → Y) → ◯ modalityAt X → ◯ modalityAt Y
  fmap f x = bind x (λ a → η modalityAt (f a))

open ModalFamily

identityFamily propTruncFamily : ModalFamily
identityFamily .modalityAt = identityModality
identityFamily .bind x f = f x
identityFamily .bindη _ _ = refl
propTruncFamily .modalityAt = propTruncModality
propTruncFamily .bind x f = PT.rec PT.squash₁ f x
propTruncFamily .bindη _ _ = refl
