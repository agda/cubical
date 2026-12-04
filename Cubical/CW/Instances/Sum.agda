{-# OPTIONS --safe #-}
module Cubical.CW.Instances.Sum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum as ⊎

open import Cubical.HITs.Pushout

open import Cubical.CW.Base
open import Cubical.CW.Instances.Empty
open import Cubical.CW.Instances.Pushout

private
  variable
    ℓ ℓ' ℓ'' : Level

isFinCW⊎ : {A B : Type ℓ} → isFinCW A → isFinCW B
  → isFinCW (A ⊎ B)
isFinCW⊎ {A = A} {B = B} fA fB =
  subst isFinCW
    (isoToPath PushoutEmptyDomainIso*)
    (isFinCW→isFinCWPushout {X = ⊥*} {A} {B}
      (λ()) (λ()) (snd (finCW⊥* _)) fA fB)
  where
  PushoutEmptyDomainIso* : {A : Type ℓ} {B : Type ℓ'}
    → Iso (Pushout {A = ⊥* {ℓ''}} {B = A} {C = B}
                    (λ()) (λ()))
           (A ⊎ B)
  PushoutEmptyDomainIso* .Iso.fun (inl x) = inl x
  PushoutEmptyDomainIso* .Iso.fun (inr x) = inr x
  PushoutEmptyDomainIso* .Iso.inv (inl x) = inl x
  PushoutEmptyDomainIso* .Iso.inv (inr x) = inr x
  PushoutEmptyDomainIso* .Iso.sec (inl x) = refl
  PushoutEmptyDomainIso* .Iso.sec (inr x) = refl
  PushoutEmptyDomainIso* .Iso.ret (inl x) = refl
  PushoutEmptyDomainIso* .Iso.ret (inr x) = refl
