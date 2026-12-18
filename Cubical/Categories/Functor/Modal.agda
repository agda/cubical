{-
  Modal fibers of a functor's action on objects and morphisms.
  These can live at different universe levels. A pullback can also
  raise the level of a fiber, so we require elimination into modal
  types at other levels.

  Surjectivity and fullness ask for inhabitants of fibers, which may
  be chosen or merely known to exist. Embedding and faithfulness ask
  that fibers be propositions, so propositional truncation makes no
  corresponding distinction.

  SplitSurjectiveOb F is the pointwise form of hasSection (F .F-ob).
  Keeping the fiber inside the modality lets each input have its own lift.
-}
module Cubical.Categories.Functor.Modal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection
open import Cubical.Modalities.Modality
open import Cubical.Modalities.Family
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

open Functor
open Modality
open ModalFamily

module _ {ℓ ℓ' k k'} {A : Category ℓ ℓ'} {B : Category k k'} where
  ◯SurjectiveOb : ModalFamily → Functor A B → Type (ℓ-max ℓ k)
  ◯SurjectiveOb M F =
    (y : Category.ob B) → ◯ (M .modalityAt) (fiber (F .F-ob) y)

  ◯Full : ModalFamily → Functor A B → Type (ℓ-max ℓ (ℓ-max ℓ' k'))
  ◯Full M F = (x y : Category.ob A) (g : B [ F ⟅ x ⟆ , F ⟅ y ⟆ ]) →
    ◯ (M .modalityAt) (fiber (F .F-hom {x} {y}) g)

  SplitSurjectiveOb : Functor A B → Type (ℓ-max ℓ k)
  SplitSurjectiveOb = ◯SurjectiveOb identityFamily

  SplitFull : Functor A B → Type (ℓ-max ℓ (ℓ-max ℓ' k'))
  SplitFull = ◯Full identityFamily

  -- These specializations hold by definitional equality.
  private
    module _ (F : Functor A B) where
      splitOb : ◯SurjectiveOb identityFamily F ≡ ((y : _) → fiber (F .F-ob) y)
      splitOb = refl

      splitHom : ◯Full identityFamily F ≡
        ((x y : _) (g : _) → fiber (F .F-hom {x} {y}) g)
      splitHom = refl

      mereOb : ◯SurjectiveOb propTruncFamily F ≡ isSurjection (F .F-ob)
      mereOb = refl

      mereHom : ◯Full propTruncFamily F ≡ isFull F
      mereHom = refl
