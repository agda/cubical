{-# OPTIONS --safe --lossy-unification #-}
module Cubical.Homotopy.GroupsOfSpheres where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat
open import Cubical.Data.Bool
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.FinitePresentation.Instances using (BoolAbGroupStr)
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Connected

π₀S¹⁺ : (n : ℕ) → π 0 (S₊∙ (suc n)) ≡ Unit*
π₀S¹⁺ n = ua (isContr→Equiv (∣ ptSn (suc n) ∣₂
  , (ST.elim (λ _ → isSetPathImplicit)
             (sphereElim n (λ _ → isProp→isOfHLevelSuc n (squash₂ _ _)) refl)))
    isContrUnit*)

π₁S⁰ : π 1 (S₊∙ 0) ≡ Unit*
π₁S⁰ = ua (isContr→Equiv
            (isContr→isContrSetTrunc (refl , (λ p → isSetBool _ _ _ _)))
            isContrUnit*)

π₁S²⁺ : (n : ℕ) → π 1 (S₊∙ (suc (suc n))) ≡ Unit*
π₁S²⁺ n = ua (isContr→Equiv (∣ refl ∣₂
  , (ST.elim (λ _ → isSetPathImplicit)
             λ p → TR.rec (isProp→isOfHLevelSuc n (squash₂ _ _))
                           (cong ∣_∣₂)
                           (isConnectedPath (suc n)
                            (isConnectedPathSⁿ (suc n) _ _) refl p .fst)))
    isContrUnit*)

-- π_n(S^m)
πSphere : (n m : ℕ) → AbGroup₀
πSphere 0 0 = (π 0 (S₊∙ 0)) , rem
  where
  rem : AbGroupStr ∥ Bool ∥₂
  rem = subst AbGroupStr (sym (setTruncIdempotent isSetBool)) BoolAbGroupStr
πSphere 0 (suc m) =
  (π 0 (S₊∙ (suc m))) ,
  subst AbGroupStr (sym (π₀S¹⁺ m)) (trivialAbGroup .snd)
πSphere 1 0 =
  (π 1 (S₊∙ 0)) ,
  subst AbGroupStr (sym π₁S⁰) (trivialAbGroup .snd)
πSphere 1 1 =
  Group→AbGroup (πGr 0 (S₊∙ 1))
                (ST.elim2 (λ _ _ → isSetPathImplicit) λ p q → cong ∣_∣₂ (comm-ΩS¹ p q))
πSphere 1 (suc (suc m)) =
  π 1 (S₊∙ (suc (suc m))) ,
  subst AbGroupStr (sym (π₁S²⁺ m)) (trivialAbGroup .snd)
πSphere (suc (suc n)) m = πAb n (S₊∙ m)
