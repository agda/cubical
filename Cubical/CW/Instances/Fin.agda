{-# OPTIONS --safe #-}
module Cubical.CW.Instances.Fin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence

open import Cubical.Data.Nat
open import Cubical.Data.Fin
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥

open import Cubical.CW.Base
open import Cubical.CW.Instances.Empty
open import Cubical.CW.Instances.Unit
open import Cubical.CW.Instances.Sum

isFinCWFin : (n : ℕ) → isFinCW (Fin n)
isFinCWFin zero =
  subst isFinCW (ua (uninhabEquiv (λ()) ¬Fin0))
        (snd finCW⊥)
isFinCWFin (suc n) =
  subst isFinCW (isoToPath (Iso-Fin1⊎Fin-FinSuc {n}))
    (isFinCW⊎
      (subst isFinCW
        (ua (isContr→Equiv isContrUnit*
             (fzero , isPropFin1 fzero)))
        isFinCWUnit)
    (isFinCWFin n))
