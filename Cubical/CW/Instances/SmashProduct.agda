{-# OPTIONS --safe #-}
module Cubical.CW.Instances.SmashProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

open import Cubical.Data.Unit

open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.SmashProduct

open import Cubical.CW.Base
open import Cubical.CW.Instances.Unit
open import Cubical.CW.Instances.Pushout
open import Cubical.CW.Instances.Sigma
open import Cubical.CW.Instances.Wedge

private
  variable
    ℓ : Level

module _ {A B : Pointed ℓ} (cwA : isFinCW (typ A)) (cwB : isFinCW (typ B)) where
  isFinCW⋀ : isFinCW (A ⋀ B)
  isFinCW⋀ = subst isFinCW (sym lem⋀)
                   (isFinCW→isFinCWPushout _ _ (isFinCW⋁ cwA cwB) isFinCWUnit
                     (isFinCW× (_ , cwA) (_ , cwB)))
    where
    lem⋀ : A ⋀ B ≡ Pushout {A = A ⋁ B} {B = Unit* {ℓ = ℓ}} (λ _ → tt*) ⋁↪
    lem⋀ = ua (pushoutEquiv _ _ _ _
                (idEquiv _) LiftEquiv (idEquiv _) refl refl)
