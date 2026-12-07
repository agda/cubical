{-# OPTIONS --lossy-unification --safe #-}
module Cubical.Homotopy.Loopspace.Truncation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Path

open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.GroupPath
open import Cubical.Algebra.Group.Instances.Unit
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

open import Cubical.Data.Nat renaming (elim to natElim)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit
open import Cubical.Data.Sigma

open import Cubical.HITs.EilenbergMacLane1 renaming (rec to recEM1)
open import Cubical.HITs.SetTruncation
              renaming (rec to recSetTrunc ; elim to elimSetTrunc ;
                        elim2 to elim2SetTrunc ; map to mapSetTrunc ;
                        rec2 to sRec2)
open import Cubical.HITs.Susp
open import Cubical.HITs.Truncation
              renaming (rec to recTrunc ; elim to elimTrunc)

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
              renaming (elim to elimEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.Freudenthal
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.WhiteheadsLemma


open import Cubical.Homotopy.FiberSequence.Base

private
  variable
    ℓ : Level

isIso→isIsotransport∙ : {A B C : Pointed ℓ} {f : A →∙ B} (p : B ≡ C)
  → isIso (fst f) → isIso (fst (transport (λ i → A →∙ (p i)) f))
isIso→isIsotransport∙ {A = A} {f = f} =
  J (λ X p → isIso (fst f) → isIso (fst (transport (λ i → A →∙ (p i)) f)))
     λ hf → transport (λ i → isIso (fst (transportRefl f (~ i)))) hf

Ω→id∙ : {A : Pointed ℓ} → Ω→ (id∙ A) ≡ id∙ (Ω A)
Ω→id∙ = ΣPathP (funExt (J (λ a p → refl ∙∙ p ∙∙ refl ≡ p) (∙∙lCancel refl))
               , toPathP
                 (transportPathLemmaLeft
                  (J (λ a p → refl ∙∙ p ∙∙ refl ≡ p) (∙∙lCancel refl)
                  refl)
                  (∙∙lCancel refl)
                 ∙ cong (λ p → p ⁻¹ ∙ ∙∙lCancel refl)
                   (JRefl (λ a p → refl ∙∙ p ∙∙ refl ≡ p) (∙∙lCancel refl))
                 ∙ lCancel (∙∙lCancel refl)))

PathTrunc→TruncPath : {A : Type ℓ} {a a' : A} (n : ℕ)
       → Path (∥ A ∥ (1 + n)) ∣ a ∣ ∣ a' ∣
       → hLevelTrunc n (a ≡ a')
PathTrunc→TruncPath n = Iso.fun (PathIdTruncIso n)

PathTrunc→TruncPath-refl : {A : Type ℓ} {a : A} (n : ℕ)
   → ∣ refl {x = a} ∣ₕ ≡ PathTrunc→TruncPath n refl
PathTrunc→TruncPath-refl zero = refl
PathTrunc→TruncPath-refl (suc n) = cong ∣_∣ₕ (transportRefl refl ⁻¹)

PathTrunc→TruncPath∙ : {A : Type ℓ} {a a' : A} (n : ℕ) (p : a ≡ a')
            → (Path (∥ A ∥ (1 + n)) ∣ a ∣ ∣ a' ∣ , cong ∣_∣ p)
            →∙ hLevelTrunc∙ n ((a ≡ a') , p)
PathTrunc→TruncPath∙ {A = A} {a = a} zero p =
  (PathTrunc→TruncPath zero) , refl
PathTrunc→TruncPath∙ {A = A} {a = a} (suc n) =
  J (λ a' p →
       (Path (∥ A ∥ (2 + n)) ∣ a ∣ ∣ a' ∣ , cong ∣_∣ p)
       →∙ hLevelTrunc∙ (1 + n) ((a ≡ a') , p))
    ((PathTrunc→TruncPath (suc n)) , (cong ∣_∣ (transportRefl refl)))

recTrunc∙ : {A B : Pointed ℓ} (m : ℕ)
         → isOfHLevel m (typ B)
         → (A →∙ B)
         → (hLevelTrunc∙ m A →∙ B)
recTrunc∙ zero hB f = (recTrunc hB (fst f)) , snd hB _
recTrunc∙ (suc m) hB f = (recTrunc hB (fst f)) , snd f

hLevelTrunc→∙ : {A : Pointed ℓ} (m n : ℕ)
             → ((Ω^ (suc m)) (hLevelTrunc∙ ((suc m) + n) A))
             →∙ ((Ω^ (suc m)) (hLevelTrunc∙ (m + (suc n)) A))
hLevelTrunc→∙ {A = A} zero n = id∙ (Ω (hLevelTrunc∙ (suc n) A))
hLevelTrunc→∙ {A = A} (suc m) n =
  transport (λ i → (Ω^ (suc (suc m))) (hLevelTrunc∙ ((suc (suc m)) + n) A)
             →∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ (sym (+-suc (suc m) n) i) A)))
           (id∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ ((suc (suc m)) + n) A)))

isIsoHLevelTrunc→∙ : {A : Pointed ℓ} (m n : ℕ)
  → isIso (fst (hLevelTrunc→∙ {A = A} m n))
isIsoHLevelTrunc→∙ zero n = IsoToIsIso idIso
isIsoHLevelTrunc→∙ {A = A} (suc m) n =
  isIso→isIsotransport∙
  {f = id∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ ((suc (suc m)) + n) A))}
  (λ i → ((Ω^ (suc (suc m))) (hLevelTrunc∙ (sym (+-suc (suc m) n) i) A)))
  (IsoToIsIso idIso)

Ω^Trunc→TruncΩ^ : {A : Pointed ℓ} (m n : ℕ)
          → (((Ω^ m) (hLevelTrunc∙ (m + n) A))
          →∙ hLevelTrunc∙ n ((Ω^ m) A))
Ω^Trunc→TruncΩ^ {A = A} zero n = id∙ (hLevelTrunc∙ n A)
Ω^Trunc→TruncΩ^ (suc zero) n = PathTrunc→TruncPath∙ n refl
Ω^Trunc→TruncΩ^ {A = A} (suc (suc m)) n =
  (Ω^Trunc→TruncΩ^ {A = (Ω^ (1 + m)) A} 1 n
  ∘∙ Ω→ (Ω^Trunc→TruncΩ^ (suc m) (suc n)))
  ∘∙ hLevelTrunc→∙ (suc m) n

fstPathTrunc→TruncPath∙ : {A : Pointed ℓ} (n : ℕ) {a' : typ A}
    (p : pt A ≡ a')
  → fst (PathTrunc→TruncPath∙ {A = typ A} n p)
   ≡ PathTrunc→TruncPath {A = (typ A)} {a = (pt A)} {a' = a'} n
fstPathTrunc→TruncPath∙ zero p = refl
fstPathTrunc→TruncPath∙ {A = A} (suc n) =
  J (λ a' p → fst (PathTrunc→TruncPath∙ {A = typ A} (suc n) p)
             ≡ PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = a'} (suc n))
    (transportRefl (PathTrunc→TruncPath (suc n)))

Ω^Trunc→TruncΩ^-suc : {A : Pointed ℓ} (m n : ℕ)
  → ((Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n
     ∘∙ Ω→ (Ω^Trunc→TruncΩ^ {A = A} m (suc n)))
     ∘∙ hLevelTrunc→∙ {A = A} m n)
   ≡ Ω^Trunc→TruncΩ^ (suc m) n
Ω^Trunc→TruncΩ^-suc {A = A} zero n =
  cong (λ p → (PathTrunc→TruncPath∙ n refl
                ∘∙ p)
                ∘∙ id∙ (Ω (hLevelTrunc∙ (suc n) A)))
        Ω→id∙
  ∙ ∘∙-idˡ _
  ∙ ∘∙-idˡ _
Ω^Trunc→TruncΩ^-suc (suc m) n = refl

isIsoΩ^Trunc→TruncΩ^ : {A : Pointed ℓ} (m n : ℕ)
               → isIso (fst (Ω^Trunc→TruncΩ^ {A = A} m n))
isIsoΩ^Trunc→TruncΩ^ zero n = IsoToIsIso idIso
isIsoΩ^Trunc→TruncΩ^ {A = A} (suc zero) n =
  transport (λ i → isIso
                    (fstPathTrunc→TruncPath∙ n {a' = pt A} refl (~ i)))
            (IsoToIsIso (PathIdTruncIso n))
isIsoΩ^Trunc→TruncΩ^ {A = A} (suc (suc m)) n =
  IsoToIsIso (compIso
    (isIsoToIso
                (isIsoHLevelTrunc→∙ (suc m) n))
    (compIso
      (isIsoToIso
        (isEquiv→isIso
          (isEquivΩ→ (Ω^Trunc→TruncΩ^ (suc m) (suc n))
                      (isIso→isEquiv
                      (isIsoΩ^Trunc→TruncΩ^ (suc m) (suc n))))))
      (isIsoToIso
                  (isIsoΩ^Trunc→TruncΩ^ {A = (Ω^ (suc m)) A} 1 n))))

hLevelNatComm : {A : Type ℓ} (m n : ℕ)
             → isOfHLevel ((suc m) + n) A
             → isOfHLevel (m + (suc n)) A
hLevelNatComm {A = A} m n hA =
  transport (λ i → isOfHLevel (sym (+-suc m n) i) A) hA

Ω→NatComm' : {A B : Pointed ℓ} (f : A →∙ B) (m n : ℕ) {n' : ℕ} (p : n ≡ n')
              (hB : isOfHLevel n (typ B))
              → Ω→ (Ω^→ (suc m) (recTrunc∙ n hB f))
              ≡ (Ω→ (Ω^→ (suc m) (recTrunc∙ n'
                            (transport (λ i → isOfHLevel (p i) (typ B)) hB) f))
                 ∘∙ transport (λ i → (Ω^ (suc (suc m))) (hLevelTrunc∙ n A)
                         →∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ (p i) A)))
                     (id∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ n A))))
Ω→NatComm' {A = A} {B = B} f m n = J (λ n' p → (hB : isOfHLevel n (typ B))
                      → Ω→ (Ω^→ (suc m) (recTrunc∙ n hB f))
                      ≡ (Ω→ (Ω^→ (suc m) (recTrunc∙ n'
                           (transport (λ i → isOfHLevel (p i) (typ B)) hB) f))
                      ∘∙ transport
                      (λ i → (Ω^ (suc (suc m)))
                              (hLevelTrunc∙ n A)
                         →∙ ((Ω^ (suc (suc m)))
                              (hLevelTrunc∙ (p i) A)))
                     (id∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ n A)))))
                     λ hB → (∘∙-idˡ _) ⁻¹
                           ∙ λ i →
                        (Ω→ (Ω^→ (suc m) (recTrunc∙ n
                        (transportRefl hB (~ i)) f))
                     ∘∙ transportRefl
                     (id∙ ((Ω^ (suc (suc m))) (hLevelTrunc∙ n A))) (~ i))

Ω→NatComm''' : {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ) (p : n ≡ n)
                (hB : isOfHLevel n (typ B))
                 → Ω→ (recTrunc∙ n hB f)
                  ≡ Ω→ (recTrunc∙ n
                        (transport (λ i → isOfHLevel (p i) (typ B)) hB) f)
Ω→NatComm''' {B = B} f n p hB =
  (cong (λ hB' → Ω→ (recTrunc∙ n hB' f)) (transportRefl hB)) ⁻¹
  ∙ cong
    (λ q → Ω→ (recTrunc∙ n
               (transport (λ i → isOfHLevel (q i) (typ B)) hB) f))
    (isSetℕ _ _ refl p)

Ω→NatComm'' : {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ) (p : n ≡ n)
               (hB : isOfHLevel n (typ B))
               → Ω→ (recTrunc∙ n hB f)
               ≡ (Ω→ (recTrunc∙ n
                      (transport (λ i → isOfHLevel (p i) (typ B)) hB) f)
               ∘∙ id∙ (Ω (hLevelTrunc∙ n A)))
Ω→NatComm'' {A = A} {B = B} f n p hB =
  Ω→NatComm''' f n p hB ∙ ∘∙-idˡ _ ⁻¹


Ω→NatComm : {A B : Pointed ℓ} (f : A →∙ B) (m n : ℕ)
               (hB : isOfHLevel (suc m + n) (typ B))
            → Ω→ (Ω^→ m (recTrunc∙ ((suc m) + n) hB f))
             ≡ (Ω→ (Ω^→ m (recTrunc∙ (m + (suc n)) (hLevelNatComm m n hB) f))
               ∘∙ hLevelTrunc→∙ m n)
Ω→NatComm f zero n hB =
  Ω→NatComm'' f (suc n) (sym (+-suc zero n)) hB
Ω→NatComm f (suc m) n hB =
  Ω→NatComm' f m ((suc (suc m)) + n) (sym (+-suc (suc m) n)) hB

congRecFun : {A B : Type ℓ} {a : A} (n : ℕ) {b b' : B}
             (f : A → B) (hB : isOfHLevel (suc n) B) (a' : ∥ A ∥ (1 + n))
             (q : recTrunc hB f a' ≡ b') (p : f a ≡ b) (r : ∣ a ∣ ≡ a')
          → (b ≡ b')
congRecFun n f hB =
  elimTrunc (λ _ → isOfHLevelΠ (suc n)
             (λ _ → isOfHLevelΠ (suc n)
              λ _ → isOfHLevelΠ (suc n)
              λ _ → isOfHLevelPath (suc n) hB _ _))
              λ a' q p → (λ r → (p ⁻¹) ∙∙ cong (recTrunc hB f) r ∙∙ q)

altCongRecFun : {A B : Type ℓ} {a : A} (n : ℕ) {b b' : B}
                (f : A → B) (hB : isOfHLevel (suc n) B) (a' : ∥ A ∥ (1 + n))
                (q : recTrunc hB f a' ≡ b') (p : f a ≡ b) (r : ∣ a ∣ ≡ a')
             → (b ≡ b')
altCongRecFun n f hB =
  elimTrunc (λ x → isOfHLevelΠ (suc n)
             λ _ → isOfHLevelΠ (suc n)
             λ _ → isOfHLevelΠ (suc n)
             λ _ → isOfHLevelPath (suc n) hB _ _)
            λ a' q p → recTrunc (isOfHLevelPath' n hB _ _)
                                 (λ r → p ⁻¹ ∙∙ cong f r ∙∙ q)
                      ∘ PathTrunc→TruncPath n

altCongRecFunEq : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
                  (hB : isOfHLevel (suc n) (typ B))
                  → altCongRecFun n (fst f) hB ∣ (pt A) ∣ₕ (snd f) (snd f)
                   ≡ fst ((recTrunc∙ n (isOfHLevelΩ^ 1 n hB) (Ω→ f))
                     ∘∙ Ω^Trunc→TruncΩ^ 1 n)
altCongRecFunEq zero f hB = refl
altCongRecFunEq {A = A} (suc n) f hB =
  cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)) ∘_)
       (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)

congRecFunComm'' : {A B : Type ℓ} {a : A} (n : ℕ) {b b' : B}
                   (f : A → B) (hB : isOfHLevel (suc n) B)
                   (q : f a ≡ b') (p : f a ≡ b)
                   → (congRecFun n f hB ∣ a ∣ q p refl)
                   ≡ (recTrunc (isOfHLevelPath' n hB b b')
                     (λ r → p ⁻¹ ∙∙ cong f r ∙∙ q) ∣ refl ∣ₕ)
congRecFunComm'' zero f hB q p =
  isContr→isProp (isProp→isContrPath hB _ _) _ _
congRecFunComm'' (suc n) f hB q p = refl

congRecFunComm' : {A B : Type ℓ} {a : A} (n : ℕ) {b b' : B}
                  (f : A → B) (hB : isOfHLevel (suc n) B) {a' : ∥ A ∥ (1 + n)}
                  (r : ∣ a ∣ₕ ≡ a') (q : recTrunc hB f a' ≡ b') (p : f a ≡ b)
               → congRecFun n f hB a' q p r ≡ altCongRecFun n f hB a' q p r
congRecFunComm' {a = a} n {b = b} {b' = b'} f hB =
  J (λ a' r → (q : recTrunc hB f a' ≡ b') (p : f a ≡ b)
            → congRecFun n f hB a' q p r ≡ altCongRecFun n f hB a' q p r)
    λ q p → congRecFunComm'' n f hB q p
             ∙ cong (recTrunc (isOfHLevelPath' n hB b b')
                              (λ r → p ⁻¹ ∙∙ cong f r ∙∙ q))
                    (PathTrunc→TruncPath-refl n)

congRecFunComm : {A B : Type ℓ} {a : A} (n : ℕ) {b b' : B}
                 (f : A → B) (hB : isOfHLevel (suc n) B) (a' : ∥ A ∥ (1 + n))
                 (q : recTrunc hB f a' ≡ b') (p : f a ≡ b)
              → congRecFun n f hB a' q p ≡ altCongRecFun n f hB a' q p
congRecFunComm n f hB a' q p =
  funExt (λ r → congRecFunComm' n f hB r q p)

Ω^Trunc→TruncΩ^1≡₁ : {A : Pointed ℓ} (n : ℕ)
        → Path ((Ω (hLevelTrunc∙ (suc (suc n)) A))
                 →∙ (hLevelTrunc∙ (suc n) (Ω A)))
              (Ω^Trunc→TruncΩ^ 1 (suc n))
              (PathTrunc→TruncPath (suc n) , cong ∣_∣ₕ (transportRefl refl))
Ω^Trunc→TruncΩ^1≡₁ {A = A} n = JRefl (λ a' p →
       (Path (∥ typ A ∥ (2 + n)) ∣ pt A ∣ ∣ a' ∣ , cong ∣_∣ p)
       →∙ hLevelTrunc∙ (1 + n) ((pt A ≡ a') , p))
       (PathTrunc→TruncPath (suc n) , cong ∣_∣ₕ (transportRefl refl))

Ω^Trunc→TruncΩ^1≡₂ : {A : Pointed ℓ} (n : ℕ)
        → Path ((Ω (hLevelTrunc∙ (suc (suc n)) A))
                 →∙ (hLevelTrunc∙ (suc n) (Ω A)))
                (PathTrunc→TruncPath (suc n)
                 , cong ∣_∣ₕ (transportRefl (refl {x = pt A})))
                (fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n)) ,
                      funExt⁻ (transportRefl
                      (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
                      (pt (Ω (hLevelTrunc∙ (2 + n) A)))
             ∙ (cong ∣_∣ₕ (transportRefl refl)))
Ω^Trunc→TruncΩ^1≡₂ {A = A} n =
                     ΣPathP (transportRefl (PathTrunc→TruncPath (suc n)) ⁻¹ ,
                     toPathP
                     (transportPathLemmaLeft (funExt⁻
                     (transportRefl (PathTrunc→TruncPath (suc n)))
                     (pt (Ω (hLevelTrunc∙ (2 + n) A))) ⁻¹)
                     (cong ∣_∣ₕ (transportRefl refl))
                     ∙ cong (_∙ cong ∣_∣ₕ (transportRefl refl))
                     (symInvo (funExt⁻ (transportRefl (PathTrunc→TruncPath (suc n)))
                     (pt (Ω (hLevelTrunc∙ (2 + n) A)))))))

Ω^Trunc→TruncΩ^1≡ : {A : Pointed ℓ} (n : ℕ)
           → Path ((Ω (hLevelTrunc∙ (suc (suc n)) A))
                 →∙ (hLevelTrunc∙ (suc n) (Ω A)))
           (Ω^Trunc→TruncΩ^ 1 (suc n))
           (fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n)) ,
                      funExt⁻ (transportRefl
                      (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
                      (pt (Ω (hLevelTrunc∙ (2 + n) A)))
             ∙ (cong ∣_∣ₕ (transportRefl refl)))
Ω^Trunc→TruncΩ^1≡ n =
  Ω^Trunc→TruncΩ^1≡₁ n ∙ Ω^Trunc→TruncΩ^1≡₂ n

ΩRecTruncPath : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
                   (hB : isOfHLevel (2 + n) (typ B))
              → (∣_∣ₕ {A = pt A ≡ pt A} {n = 1 + n} (refl {x = pt (fst A , snd A)}) ≡ ∣ transport refl (refl {x = pt (fst A , snd A)}) ∣ₕ)
              →
  recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f))
      (fst (PathTrunc→TruncPath∙ (suc n) (λ _ → pt (fst A , snd A)))
       (pt (Ω (hLevelTrunc∙ (2 + n) A))))
      ≡
      recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f))
      ∣ (λ _ → pt (fst A , snd A)) ∣ₕ
ΩRecTruncPath {A = A} n f hB = λ p → cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                       ( p
                       ∙ (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
                                 (pt (Ω (hLevelTrunc∙ (2 + n) A))) ⁻¹)) ⁻¹

ΩRecTruncPathEq : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
             (hB : isOfHLevel (2 + n) (typ B))
           → (funExt⁻ (congRecFunComm (suc n) (fst f) hB
                       (∣ pt A ∣ₕ) (snd f) (snd f)
                     ∙ altCongRecFunEq (suc n) f hB)
                     (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹
            ≡ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                   (funExt⁻ (transportRefl
                      (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
                      (pt (Ω (hLevelTrunc∙ (2 + n) A)))
             ∙ (cong ∣_∣ₕ (transportRefl refl)))
ΩRecTruncPathEq {A = A} {B = B} n f hB =
  (funExt⁻ (congRecFunComm (suc n) (fst f) hB
            (∣ pt A ∣ₕ) (snd f) (snd f)
           ∙ altCongRecFunEq (suc n) f hB)
           (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹
  ≡⟨ cong _⁻¹ (cong-∙ (λ h → h (pt (Ω (hLevelTrunc∙ (2 + n) A))))
                       (congRecFunComm (suc n) (fst f) hB
                         (∣ pt A ∣ₕ) (snd f) (snd f))
                       (altCongRecFunEq (suc n) f hB)) ⟩
  ( funExt⁻ (congRecFunComm (suc n) (fst f) hB
             (∣ pt A ∣ₕ) (snd f) (snd f))
            (pt (Ω (hLevelTrunc∙ (2 + n) A)))
  ∙ funExt⁻ (altCongRecFunEq (suc n) f hB)
            (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹
  ≡⟨ refl ⟩
  ( congRecFunComm' (suc n) (fst f) hB
                    (pt (Ω (hLevelTrunc∙ (2 + n) A))) (snd f) (snd f)
  ∙ funExt⁻ (altCongRecFunEq (suc n) f hB)
            (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹
  ≡⟨ refl ⟩
  ( congRecFunComm' (suc n) (fst f) hB
                     (pt (Ω (hLevelTrunc∙ (2 + n) A))) (snd f) (snd f)
  ∙ funExt⁻ (cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)) ∘_)
            (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹))
           (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹
  ≡⟨ refl ⟩
  ( congRecFunComm' (suc n) (fst f) hB
                    (pt (Ω (hLevelTrunc∙ (2 + n) A))) (snd f) (snd f)
  ∙ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
    (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
             (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹
  ≡⟨ cong (λ p → (p ∙
                   cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                   (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
                   (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹)
           (funExt⁻
           (funExt⁻ (JRefl (λ a' r → (q : recTrunc hB (fst f) a' ≡ (snd B))
                                      (p : (fst f) (pt A) ≡ (pt B))
            → congRecFun (suc n) (fst f) hB a' q p r
            ≡ altCongRecFun (suc n) (fst f) hB a' q p r)
            (λ p q →
           refl ∙ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB)
                                 (λ s → q ⁻¹ ∙∙ cong (fst f) s ∙∙ p))
                       (PathTrunc→TruncPath-refl (suc n))))
           (snd f)) (snd f)) ⟩
  ( (refl ∙ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                 (PathTrunc→TruncPath-refl (suc n)))
  ∙ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
    (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
             (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹
  ≡⟨ cong (λ p → (p ∙
              cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
              (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
               (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹)
           ((lUnit (cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                         (PathTrunc→TruncPath-refl (suc n)))) ⁻¹) ⟩
  ( cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
          (PathTrunc→TruncPath-refl (suc n))
  ∙ cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
    (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
             (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹
  ≡⟨ cong _⁻¹ ((cong-∙ (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
                      (PathTrunc→TruncPath-refl (suc n))
                      (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
                               (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹) ⟩
  (cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
    ((PathTrunc→TruncPath-refl (suc n))
  ∙ (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
             (pt (Ω (hLevelTrunc∙ (2 + n) A)))))) ⁻¹
  ≡⟨ refl ⟩
  cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
  ((PathTrunc→TruncPath-refl (suc n)
  ∙ funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl ⁻¹)
            (pt (Ω (hLevelTrunc∙ (2 + n) A)))) ⁻¹)
  ≡⟨ refl ⟩
  ΩRecTruncPath n f hB (cong ∣_∣ₕ (transportRefl refl ⁻¹))
  ≡⟨ refl ⟩
  cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
  (((cong ∣_∣ₕ (transportRefl refl)) ⁻¹
  ∙ (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
             (pt (Ω (hLevelTrunc∙ (2 + n) A))) ⁻¹)) ⁻¹)
  ≡⟨ cong (cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f))))
          (symDistr ((cong ∣_∣ₕ (transportRefl refl)) ⁻¹)
          (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
                   (pt (Ω (hLevelTrunc∙ (2 + n) A))) ⁻¹))
     ∙ cong (cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f))))
            ( cong (_∙ (cong ∣_∣ₕ (transportRefl refl))  ⁻¹ ⁻¹)
                   (symInvo (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
                                     (pt (Ω (hLevelTrunc∙ (2 + n) A))))) ⁻¹
            ∙ cong (funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
                             (pt (Ω (hLevelTrunc∙ (2 + n) A))) ∙_)
                    (symInvo (cong ∣_∣ₕ (transportRefl refl)) ⁻¹)) ⟩
  cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
  ( funExt⁻ (fstPathTrunc→TruncPath∙ (suc n) refl)
            (pt (Ω (hLevelTrunc∙ (2 + n) A)))
  ∙ (cong ∣_∣ₕ (transportRefl refl)))
  ≡⟨ cong (λ p →
     cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
     ( funExt⁻ p (pt (Ω (hLevelTrunc∙ (2 + n) A)))
     ∙ (cong ∣_∣ₕ (transportRefl refl))))
     (JRefl (λ a' p → fst (PathTrunc→TruncPath∙ {A = typ A} (suc n) p)
             ≡ PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = a'} (suc n))
            (transportRefl
            (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))) ⟩
  cong (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
  ( funExt⁻
       (transportRefl (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
       (pt (Ω (hLevelTrunc∙ (2 + n) A)))
  ∙ (cong ∣_∣ₕ (transportRefl refl))) ∎

recTrunc∘∙≡ : {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ)
              (hB : isOfHLevel (suc (suc n)) (typ B))
           → Path (Ω (hLevelTrunc∙ (suc (suc n)) A) →∙ (Ω B))
             (( (recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
              ∘ (fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n)))
              , ( funExt⁻ ( congRecFunComm (suc n) (fst f) hB
                                           ∣ pt A ∣ (snd f) (snd f)
                          ∙ altCongRecFunEq (suc n) f hB)
                          (pt (Ω (hLevelTrunc∙ (suc (suc n)) A)))) ⁻¹
                ∙ (∙∙lCancel (snd f))))
            ((( recTrunc∙ (suc n) (isOfHLevelΩ^ 1 (suc n) hB) (Ω→ f))
             ∘∙ ( fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n))
                , funExt⁻
                   ( transportRefl
                     (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
                   ( pt (Ω (hLevelTrunc∙ (2 + n) A)))
                   ∙ (cong ∣_∣ₕ (transportRefl refl)))))
recTrunc∘∙≡ f n hB =
  ΣPathP (refl , toPathP ( transportRefl _
                         ∙ cong (_∙ ∙∙lCancel (snd f)) (ΩRecTruncPathEq n f hB)))

ΩRecComm : {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ)
           (hB : isOfHLevel (suc n) (typ B))
        → (Ω→ (recTrunc∙ (suc n) hB f))
         ≡ (recTrunc∙ n (isOfHLevelΩ^ 1 n hB) (Ω→ f)) ∘∙ Ω^Trunc→TruncΩ^ 1 n
ΩRecComm f zero hB =
  ΣPathP (isContr→isProp (isContrΠ λ _ → isProp→isContrPath hB _ _) _ _
        , toPathP
          (((snd (isContr→isContrPath (isProp→isContrPath hB _ _) _ _)) _) ⁻¹
          ∙ snd (isContr→isContrPath (isProp→isContrPath hB _ _) _ _) _))
ΩRecComm {A = A} f (suc n) hB =
  (Ω→ (recTrunc∙ (suc (suc n)) hB f))
  ≡⟨ ΣPathP (((congRecFunComm (suc n) (fst f) hB _ (snd f) (snd f)
         ∙ altCongRecFunEq (suc n) f hB))
         , toPathP (transportPathLemmaLeft _ _)) ⟩
  ((recTrunc (isOfHLevelΩ^ 1 (suc n) hB) (fst (Ω→ f)))
  ∘ (fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n))) ,
  (funExt⁻ (congRecFunComm (suc n) (fst f) hB _ (snd f) (snd f)
             ∙ altCongRecFunEq (suc n) f hB)
            (pt (Ω (hLevelTrunc∙ (suc (suc n)) A)))) ⁻¹
  ∙ (∙∙lCancel (snd f)))
  ≡⟨ recTrunc∘∙≡ f n hB ⟩
  ((recTrunc∙ (suc n) (isOfHLevelΩ^ 1 (suc n) hB) (Ω→ f))
  ∘∙ (fst (Ω^Trunc→TruncΩ^ {A = A} 1 (suc n)) ,
                      funExt⁻ (transportRefl
                      (PathTrunc→TruncPath {A = typ A} {a = pt A} {a' = pt A} (suc n)))
                      (pt (Ω (hLevelTrunc∙ (2 + n) A)))
             ∙ (cong ∣_∣ₕ (transportRefl refl))))
  ≡⟨ cong ((recTrunc∙ (suc n) (isOfHLevelΩ^ 1 (suc n) hB) (Ω→ f)) ∘∙_)
     (Ω^Trunc→TruncΩ^1≡ n ⁻¹) ⟩
  (recTrunc∙ (suc n) (isOfHLevelΩ^ 1 (suc n) hB) (Ω→ f))
  ∘∙ Ω^Trunc→TruncΩ^ 1 (suc n) ∎

Ω^RecComm : {A B : Pointed ℓ} (f : A →∙ B) (m n : ℕ)
            (hB : isOfHLevel (m + n) (typ B))
         → ((Ω^→ m) (recTrunc∙ (m + n) hB f))
          ≡ (recTrunc∙ n (isOfHLevelΩ^ m n hB) ((Ω^→ m) f)) ∘∙ Ω^Trunc→TruncΩ^ m n
Ω^RecComm f zero n hB = ∘∙-idˡ _ ⁻¹
Ω^RecComm {A = A} f (suc m) n hB =
  Ω→ (Ω^→ m (recTrunc∙ ((suc m) + n) hB f))
   ≡⟨ Ω→NatComm f m n hB ⟩
  Ω→ (Ω^→ m (recTrunc∙ (m + (suc n)) (hLevelNatComm m n hB) f))
  ∘∙ hLevelTrunc→∙ m n
   ≡⟨ cong (λ t → Ω→ t ∘∙ hLevelTrunc→∙ m n)
           (Ω^RecComm f m (suc n) (hLevelNatComm m n hB)) ⟩
  Ω→ (recTrunc∙ (suc n) (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))
                 ((Ω^→ m) f)
  ∘∙ Ω^Trunc→TruncΩ^ m (suc n))
  ∘∙ hLevelTrunc→∙ m n
   ≡⟨ cong (_∘∙ hLevelTrunc→∙ m n)
           (Ω→∘∙ (recTrunc∙ (suc n) (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))
                                     ((Ω^→ m) f))
                  (Ω^Trunc→TruncΩ^ m (suc n))) ⟩
  (Ω→ (recTrunc∙ (suc n) (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))
                  ((Ω^→ m) f))
  ∘∙ Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
  ∘∙ hLevelTrunc→∙ m n
   ≡⟨ ∘∙-assoc (Ω→ (recTrunc∙ (suc n)
                    (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))
                    ((Ω^→ m) f)))
               (Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
               (hLevelTrunc→∙ m n) ⟩
  Ω→ (recTrunc∙ (suc n) (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))
                 ((Ω^→ m) f))
  ∘∙ (Ω→ (Ω^Trunc→TruncΩ^ m (suc n))
  ∘∙ hLevelTrunc→∙ m n)
   ≡⟨ cong (_∘∙ (Ω→ (Ω^Trunc→TruncΩ^ m (suc n))
                 ∘∙ hLevelTrunc→∙ m n))
            (ΩRecComm ((Ω^→ m) f) n
                      (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB))) ⟩
  (recTrunc∙ n (isOfHLevelΩ^ 1 n (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB)))
             (Ω→ ((Ω^→ m) f))
  ∘∙ Ω^Trunc→TruncΩ^ 1 n)
  ∘∙ (Ω→ (Ω^Trunc→TruncΩ^ m (suc n))
  ∘∙ hLevelTrunc→∙ m n)
   ≡⟨ ∘∙-assoc (recTrunc∙ n (isOfHLevelΩ^ 1 n
                             (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB)))
                             ((Ω^→ (suc m)) f))
                (Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n)
                (Ω→ (Ω^Trunc→TruncΩ^ m (suc n))
                ∘∙ hLevelTrunc→∙ m n) ⟩
  recTrunc∙ n (isOfHLevelΩ^ 1 n (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB)))
            ((Ω^→ (suc m)) f)
  ∘∙ (Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n
  ∘∙ (Ω→ (Ω^Trunc→TruncΩ^ m (suc n))
  ∘∙ hLevelTrunc→∙ m n))
   ≡⟨ cong ((recTrunc∙ n (isOfHLevelΩ^ 1 n (isOfHLevelΩ^ m (suc n)
                         (hLevelNatComm m n hB)))
                         ((Ω^→ (suc m)) f)) ∘∙_)
            ((∘∙-assoc (Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n)
                       (Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
                       (hLevelTrunc→∙ m n)) ⁻¹) ⟩
  recTrunc∙ n (isOfHLevelΩ^ 1 n (isOfHLevelΩ^ m (suc n) (hLevelNatComm m n hB)))
            ((Ω^→ (suc m)) f)
  ∘∙ ((Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n
  ∘∙ Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
  ∘∙ hLevelTrunc→∙ m n)
   ≡⟨ cong (λ H
            → recTrunc∙ n H ((Ω^→ (suc m)) f)
              ∘∙ ((Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n
              ∘∙ Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
              ∘∙ hLevelTrunc→∙ m n))
            (isPropIsOfHLevel n _ _) ⟩
  (recTrunc∙ n (isOfHLevelΩ^ (suc m) n hB) ((Ω^→ (suc m)) f)
  ∘∙ (((Ω^Trunc→TruncΩ^ {A = (Ω^ m) A} 1 n
  ∘∙ Ω→ (Ω^Trunc→TruncΩ^ m (suc n)))
  ∘∙ hLevelTrunc→∙ m n)))
   ≡⟨ cong (recTrunc∙ n (isOfHLevelΩ^ (suc m) n hB) ((Ω^→ (suc m)) f) ∘∙_)
      (Ω^Trunc→TruncΩ^-suc m n) ⟩
  recTrunc∙ n (isOfHLevelΩ^ (suc m) n hB) ((Ω^→ (suc m)) f)
  ∘∙ Ω^Trunc→TruncΩ^ (suc m) n ∎

isIsoπFunRecTrunc∙ : {A B : Pointed ℓ} (f : A →∙ B) (m n : ℕ)
            (hB : isOfHLevel ((suc m) + (2 + n)) (typ B))
         → isIso (πFun m f)
         → isIso (πFun m (recTrunc∙ ((suc m) + (2 + n)) hB f))
isIsoπFunRecTrunc∙ {A = A} {B = B} f m n hB hf =
  transport
  (λ i → isIso (mapSetTrunc (fst (Ω^RecComm f (suc m) (2 + n) hB (~ i)))))
  (transport
  (λ i → isIso (mapFunctorial (fst (Ω^Trunc→TruncΩ^ {A = A} (suc m) (2 + n)))
                               (fst (recTrunc∙ (2 + n) (isOfHLevelΩ^ (suc m) (2 + n) hB)
                                      ((Ω^→ (suc m)) f))) i))
  (isIsoComp (mapSetTrunc (fst (Ω^Trunc→TruncΩ^ (suc m) (2 + n))))
             (mapSetTrunc (fst (recTrunc∙ (2 + n) (isOfHLevelΩ^ (suc m) (2 + n) hB)
                                            ((Ω^→ (suc m)) f))))
             (isIsoCancelRight
               (mapSetTrunc ∣_∣ₕ)
               (mapSetTrunc
                (fst (recTrunc∙ (2 + n) (isOfHLevelΩ^ (suc m) (2 + n) hB)
                      ((Ω^→ (suc m)) f))))
               (iso∣-∣ₕ n)
               (transport
               (λ i → isIso
               (SetMapRecNeut (typ ((Ω^ (suc m)) A)) (typ ((Ω^ (suc m)) B))
               (2 + n) (fst ((Ω^→ (suc m)) f)) (isOfHLevelΩ^ (suc m) (2 + n) hB)
               (~ i)))
               hf))
             (IsoToIsIso (setTruncIso (isIsoToIso (isIsoΩ^Trunc→TruncΩ^ (suc m) (2 + n)))))))

4+n≡ : (n : ℕ) → (4 + n) ≡ (suc (suc n)) + (2 + 0)
4+n≡ n = cong (λ m → suc (suc m)) (+-comm 2 n)

isIsoπFunRecTrunc∙' : {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ)
              (hB : isOfHLevel (4 + n) (typ B))
           → isIso (πFun (1 + n) f)
           → isIso (πFun (1 + n) (recTrunc∙ (4 + n) hB f))
isIsoπFunRecTrunc∙' {B = B} f n =
  transport (λ i → ((hB : isOfHLevel (4+n≡ n (~ i)) (typ B))
                 → isIso (πFun (suc n) f)
                 → isIso (πFun (suc n) (recTrunc∙ (4+n≡ n (~ i)) hB f))))
             (isIsoπFunRecTrunc∙ f (suc n) 0)
