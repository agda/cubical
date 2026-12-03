{-# OPTIONS --safe #-}
module Cubical.CW.Instances.Wedge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

open import Cubical.Data.Unit

open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge

open import Cubical.CW.Base
open import Cubical.CW.Instances.Unit
open import Cubical.CW.Instances.Pushout

private
  variable
    ℓ : Level

module _ {A B : Pointed ℓ} (cwA : isFinCW (typ A)) (cwB : isFinCW (typ B)) where
  isFinCW⋁ : isFinCW (A ⋁ B)
  isFinCW⋁ = subst isFinCW (sym lem)
                   (isFinCW→isFinCWPushout _ _ isFinCWUnit cwA cwB)
    where
    lem : A ⋁ B ≡ Pushout {A = Unit* {ℓ = ℓ}} (λ _ → pt A) (λ _ → pt B)
    lem = ua (pushoutEquiv _ _ _ _ LiftEquiv (idEquiv _) (idEquiv _) refl refl)
