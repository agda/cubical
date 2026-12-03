{-# OPTIONS --lossy-unification --safe #-}
module Cubical.Homotopy.SerreFiniteness.Theorem where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

open import Cubical.Data.Nat renaming (isEven to isEvenℕ ; _+_ to _+ℕ_)
open import Cubical.Data.Bool hiding (_≤_)
open import Cubical.Data.Unit
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma

open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.FinitePresentation
open import Cubical.Algebra.AbGroup.FinitePresentation.Instances
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Unit

open import Cubical.HITs.S1
open import Cubical.HITs.Sn hiding (S)
open import Cubical.HITs.Susp
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation as TR

open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Properties
open import Cubical.Homotopy.Group.PinSn
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.ConnectedCover.Base
open import Cubical.Homotopy.ConnectedCover.EMFiber
open import Cubical.Homotopy.SerreFiniteness.StablyAlmostFinite
open import Cubical.Homotopy.SerreFiniteness.Ganea

private
  variable
    ℓ ℓ' : Level

isFPId : (X : Pointed ℓ) (n : ℕ) → isFinitelyPresented (πAb n (X < (suc n) >)) ≡ isFinitelyPresented (πAb n X)
isFPId X n = λ i → isFinitelyPresented (πConnCovEq X n n ≤-refl i)

mutual
  saf→isFPπ : (X : Pointed ℓ) (safX : saf X) (scX : isConnected 3 (typ X)) (n : ℕ)
    → isFinitelyPresented (πAb n X)
  saf→isFPπ X safX scX zero = saf→isFPBottomπ X safX 0 scX
  saf→isFPπ X safX scX (suc n) =
    transport (isFPId X (suc n)) (saf→isFPBottomπ (X < (2 +ℕ n) >) (saf→saf<-> X safX scX (suc n)) (suc n) (ConnCovIsConn X (2 +ℕ n)))

  saf→saf<-> : (X : Pointed ℓ) (safX : saf X) (scX : isConnected 3 (typ X)) (n : ℕ)
    → saf (X < (suc n) >)
  saf→saf<-> X safX scX 0 = transport (λ i → saf (1ConnCovEq X scX i)) safX
  saf→saf<-> X safX scX (suc n) =
    safTotal (<->EMFibSeq X n) (Conn→ConnConnCov X 3 (suc n) scX)
      (saf→saf<-> X safX scX n) (isFP→safEM' (πAb n X) (saf→isFPπ X safX scX n) n)

-- Universe polymorphic for demonstration purposes,
-- but should get specialized back to spheres in ℓ-zero
isFPπAbSn : {ℓ : Level} (n m : ℕ) → isFinitelyPresented (πAb n (S {ℓ = ℓ} (2 +ℕ m)))
isFPπAbSn n m = saf→isFPπ (S (2 +ℕ m)) (saf-Sn (2 +ℕ m)) rem2 n
  where
  rem1 : isConnected 3 (S₊ (2 +ℕ m))
  rem1 = isConnectedSubtr' m 3 (sphereConnected (suc (suc m)))

  rem2 : isConnected 3 (S (2 +ℕ m) .fst)
  rem2 = isConnectedRetractFromIso 3 rUnit*×Iso rem1

-- π_{n+2}(S⁰) = 0
πAbS⁰≡0 : (n : ℕ) → πAb n (S₊∙ 0) ≡ trivialAbGroup
πAbS⁰≡0 n = AbGroupPath _ _ .fst (AbGroupIso→AbGroupEquiv suff)
  where
  boo : isContr (π (suc (suc n)) (S₊∙ 0))
  boo = πVanish 2 (suc (suc n)) ((suc n)
                 , cong suc (+-comm n 2)) isSetBool

  suff : GroupIso (πGr (suc n) (S₊∙ 0)) UnitGroup
  suff = compGroupIso (contrGroupIsoUnit boo) UnitGroupIsoUnit

-- π_{n+2}(S¹) = 0
πAbS¹≡0 : (n : ℕ) → πAb n (S₊∙ 1) ≡ trivialAbGroup
πAbS¹≡0 n = AbGroupPath _ _ .fst (AbGroupIso→AbGroupEquiv suff)
  where
  rem : isContr (π (suc (suc n)) (S₊∙ 1))
  rem = πVanish 3 (suc (suc n)) (n , +-comm n 3) isGroupoidS¹

  suff : GroupIso (πGr (suc n) (S₊∙ 1)) UnitGroup
  suff = compGroupIso (contrGroupIsoUnit rem) UnitGroupIsoUnit

isFPπAbS₊ : (n m : ℕ) → isFinitelyPresented (πAb n (S₊∙ m))
isFPπAbS₊ n 0 = subst isFinitelyPresented (sym (πAbS⁰≡0 n)) isFPTrivialAbGroup
isFPπAbS₊ n 1 = subst isFinitelyPresented (sym (πAbS¹≡0 n)) isFPTrivialAbGroup
isFPπAbS₊ n (suc (suc m)) = subst (λ A → isFinitelyPresented (πAb n A)) (sym rem) (isFPπAbSn n m)
  where
  rem : S₊∙ (suc (suc m)) ≡ S (suc (suc m))
  rem = ΣPathP ((isoToPath (iso (λ x → (x , tt*)) fst (λ { (x , tt*) → refl }) λ _ → refl))
               , toPathP (λ i → north , tt*))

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

isFPπSphere : (n m : ℕ) → isFinitelyPresented (πSphere n m)
isFPπSphere 0 0 = subst isFinitelyPresented (fst (AbGroupPath _ _)
  ((invEquiv (setTruncIdempotent≃ isSetBool))
  , makeIsGroupHom λ _ _ → refl)) isFPBool
isFPπSphere 0 (suc m) = subst isFinitelyPresented
  (sym (fst (AbGroupPath _ _)
  (pathToEquiv (π₀S¹⁺ m) , (makeIsGroupHom λ _ _ → refl))))
  isFPTrivialAbGroup
isFPπSphere 1 0 = subst isFinitelyPresented (sym (fst (AbGroupPath _ _)
  (pathToEquiv π₁S⁰ , (makeIsGroupHom λ _ _ → refl)))) isFPTrivialAbGroup
isFPπSphere 1 1 =
  subst isFinitelyPresented (fst (AbGroupPath _ _)
                  (AbGroupIso→AbGroupEquiv (invGroupIso (πₙSⁿ≅ℤ 0))))
        isFPℤ
isFPπSphere 1 (suc (suc m)) =
  subst isFinitelyPresented (sym (fst (AbGroupPath _ _)
                       (pathToEquiv (π₁S²⁺ m) , (makeIsGroupHom λ _ _ → refl))))
        isFPTrivialAbGroup
isFPπSphere (suc (suc n)) m = isFPπAbS₊ n m
