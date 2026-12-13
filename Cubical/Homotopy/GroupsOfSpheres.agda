{-# OPTIONS --safe --lossy-unification #-}
{-

This file defines πSphere n m = πₙ(Sᵐ) as an abelian group and collects
the homotopy groups of spheres that are computed in the library:

  π₀(S⁰)          ≃ ℤ/2   (π₀S⁰≃ℤ/2)
  πₙ(Sᵐ), n < m   ≃ 0     (πₙSᵐ≃0)
  πₙ₊₁(S⁰)        ≃ 0     (πₙ₊₁S⁰≃0)
  πₙ₊₂(S¹)        ≃ 0     (πₙ₊₂S¹≃0)
  πₙ₊₁(Sⁿ⁺¹)      ≃ ℤ     (πₙ₊₁Sⁿ⁺¹≃ℤ)
  π₃(S²)          ≃ ℤ     (π₃S²≃ℤ)
  π₄(S³)          ≃ ℤ/2   (π₄S³≃ℤ/2)
  π₄(S²)          ≃ ℤ/2   (π₄S²≃ℤ/2)
  πₙ₊₄(Sⁿ⁺³)      ≃ ℤ/2   (πₙ₊₄Sⁿ⁺³≃ℤ/2)

and the following general isomorphisms:

  πₙ₊₁(Sᵐ⁺¹) ≃ πₙ₊₂(Sᵐ⁺²) for n < 2m   (πSphereSuspEquiv, Freudenthal)
  πₙ₊₃(S³)   ≃ πₙ₊₃(S²)                (πₙ₊₃S³≃πₙ₊₃S², Hopf fibration)

-}
module Cubical.Homotopy.GroupsOfSpheres where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (_<_ ; ¬-<-zero ; <-irrefl)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Bool
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.FinitePresentation.Instances using (BoolAbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.Int
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Unit
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Properties
open import Cubical.Homotopy.Group.PinSn
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.Group.Pi3S2
open import Cubical.Homotopy.Group.Pi4S3.BrunerieNumber
open import Cubical.Homotopy.HopfInvariant.Brunerie using (Brunerie≡2)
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

-- π_n(S^m) as an abelian group
πSphere : (n m : ℕ) → AbGroup₀
πSphere 0 0 = (π 0 (S₊∙ 0)) ,
  subst AbGroupStr (sym (setTruncIdempotent isSetBool)) BoolAbGroupStr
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

-- An abelian group with contractible carrier is trivial
private
  isContr→≃0 : (A : AbGroup₀) → isContr (fst A) → AbGroupEquiv A (trivialAbGroup {ℓ-zero})
  isContr→≃0 A c = GroupIso→GroupEquiv (compGroupIso (contrGroupIsoUnit c) UnitGroupIsoUnit)

------------------------------------------------------------------------
-- π₀(S⁰) ≃ ℤ/2

πSphere₀₀≡Bool : πSphere 0 0 ≡ (Bool , BoolAbGroupStr)
πSphere₀₀≡Bool =
  ΣPathP ( setTruncIdempotent isSetBool
         , symP (subst-filler AbGroupStr (sym (setTruncIdempotent isSetBool))
                              BoolAbGroupStr))

π₀S⁰≃ℤ/2 : AbGroupEquiv (πSphere 0 0) (ℤAbGroup/ 2)
π₀S⁰≃ℤ/2 = subst (λ A → AbGroupEquiv A (ℤAbGroup/ 2)) (sym πSphere₀₀≡Bool)
                 (GroupIso→GroupEquiv Bool≅ℤGroup/2)

------------------------------------------------------------------------
-- πₙ(Sᵐ) ≃ 0 for n < m

-- Sᵐ is (m-1)-connected, so its homotopy groups below m vanish
isContrπSphereBelow : (n m : ℕ) → (2 + n) < m → isContr (π (2 + n) (S₊∙ m))
isContrπSphereBelow n m (j , p) =
  isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (isConnectedPath^ 2 (2 + n) (S₊∙ m)
      (isConnectedSubtr (2 + (2 + n)) j
        (subst (λ k → isConnected k (S₊ m))
               (sym (+-suc j (suc (2 + n)) ∙ cong suc p))
               (sphereConnected m))))

πₙSᵐ≃0 : (n m : ℕ) → n < m → AbGroupEquiv (πSphere n m) (trivialAbGroup {ℓ-zero})
πₙSᵐ≃0 0 0 p = ⊥.rec (¬-<-zero p)
πₙSᵐ≃0 0 (suc m) _ =
  isContr→≃0 (πSphere 0 (suc m)) (subst isContr (sym (π₀S¹⁺ m)) isContrUnit*)
πₙSᵐ≃0 1 0 p = ⊥.rec (¬-<-zero p)
πₙSᵐ≃0 1 1 p = ⊥.rec (<-irrefl p)
πₙSᵐ≃0 1 (suc (suc m)) _ =
  isContr→≃0 (πSphere 1 (suc (suc m))) (subst isContr (sym (π₁S²⁺ m)) isContrUnit*)
πₙSᵐ≃0 (suc (suc n)) m p =
  isContr→≃0 (πSphere (2 + n) m) (isContrπSphereBelow n m p)

------------------------------------------------------------------------
-- πₙ₊₁(S⁰) ≃ 0 and πₙ₊₂(S¹) ≃ 0

πₙ₊₁S⁰≃0 : (n : ℕ) → AbGroupEquiv (πSphere (suc n) 0) (trivialAbGroup {ℓ-zero})
πₙ₊₁S⁰≃0 0       = isContr→≃0 (πSphere 1 0) (subst isContr (sym π₁S⁰) isContrUnit*)
πₙ₊₁S⁰≃0 (suc n) =
  isContr→≃0 (πSphere (2 + n) 0)
    (πVanish 2 (suc (suc n)) ((suc n) , cong suc (+-comm n 2)) isSetBool)

πₙ₊₂S¹≃0 : (n : ℕ) → AbGroupEquiv (πSphere (2 + n) 1) (trivialAbGroup {ℓ-zero})
πₙ₊₂S¹≃0 n =
  isContr→≃0 (πSphere (2 + n) 1)
    (πVanish 3 (suc (suc n)) (n , +-comm n 3) isGroupoidS¹)

------------------------------------------------------------------------
-- πₙ₊₁(Sⁿ⁺¹) ≃ ℤ

πₙ₊₁Sⁿ⁺¹≃ℤ : (n : ℕ) → AbGroupEquiv (πSphere (1 + n) (1 + n)) ℤAbGroup
πₙ₊₁Sⁿ⁺¹≃ℤ 0       = GroupIso→GroupEquiv (πₙSⁿ≅ℤ 0)
πₙ₊₁Sⁿ⁺¹≃ℤ (suc n) = GroupIso→GroupEquiv (πₙSⁿ≅ℤ (suc n))

------------------------------------------------------------------------
-- π₃(S²) ≃ ℤ

π₃S²≃ℤ : AbGroupEquiv (πSphere 3 2) ℤAbGroup
π₃S²≃ℤ =
  compGroupEquiv (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr 2 (S₊∙ 2)))) π₃S²≅ℤ

------------------------------------------------------------------------
-- π₄(S³) ≃ ℤ/2

π₄S³≃ℤ/2 : AbGroupEquiv (πSphere 4 3) (ℤAbGroup/ 2)
π₄S³≃ℤ/2 =
  compGroupEquiv (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr 3 (S₊∙ 3))))
    (subst (GroupEquiv (π'Gr 3 (S₊∙ 3))) (cong ℤGroup/_ Brunerie≡2) BrunerieIso)

------------------------------------------------------------------------
-- Freudenthal: πₙ₊₁(Sᵐ⁺¹) ≃ πₙ₊₂(Sᵐ⁺²) for n < 2m

πSphereSuspEquiv : (n m : ℕ) → n < m + m
  → AbGroupEquiv (πSphere (1 + n) (1 + m)) (πSphere (2 + n) (2 + m))
πSphereSuspEquiv 0 0 p       = ⊥.rec (¬-<-zero p)
πSphereSuspEquiv 0 (suc m) _ =
  compGroupEquiv (πₙSᵐ≃0 1 (2 + m) (m , +-comm m 2))
                 (invGroupEquiv (πₙSᵐ≃0 2 (3 + m) (m , +-comm m 3)))
πSphereSuspEquiv (suc n) m p =
  GroupIso→GroupEquiv
    (compGroupIso (invGroupIso (π'Gr≅πGr (suc n) (S₊∙ (suc m))))
      (compGroupIso (suspMapπ'GroupIso (suc n) m p)
                    (π'Gr≅πGr (2 + n) (S₊∙ (2 + m)))))

------------------------------------------------------------------------
-- Hopf fibration: πₙ₊₃(S³) ≃ πₙ₊₃(S²)

πₙ₊₃S³≃πₙ₊₃S² : (n : ℕ) → AbGroupEquiv (πSphere (3 + n) 3) (πSphere (3 + n) 2)
πₙ₊₃S³≃πₙ₊₃S² n =
  compGroupEquiv
    (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr (2 + n) (S₊∙ 3))))
    (compGroupEquiv (π'S³≅π'S² n)
                    (GroupIso→GroupEquiv (π'Gr≅πGr (2 + n) (S₊∙ 2))))

------------------------------------------------------------------------
-- π₄(S²) ≃ ℤ/2

π₄S²≃ℤ/2 : AbGroupEquiv (πSphere 4 2) (ℤAbGroup/ 2)
π₄S²≃ℤ/2 = compGroupEquiv (invGroupEquiv (πₙ₊₃S³≃πₙ₊₃S² 1)) π₄S³≃ℤ/2

------------------------------------------------------------------------
-- πₙ₊₄(Sⁿ⁺³) ≃ ℤ/2

πₙ₊₄Sⁿ⁺³≃ℤ/2 : (n : ℕ) → AbGroupEquiv (πSphere (4 + n) (3 + n)) (ℤAbGroup/ 2)
πₙ₊₄Sⁿ⁺³≃ℤ/2 0       = π₄S³≃ℤ/2
πₙ₊₄Sⁿ⁺³≃ℤ/2 (suc n) =
  compGroupEquiv
    (invGroupEquiv
      (πSphereSuspEquiv (3 + n) (2 + n)
        (n , +-suc n (3 + n) ∙ cong suc (+-suc n (2 + n)))))
    (πₙ₊₄Sⁿ⁺³≃ℤ/2 n)
