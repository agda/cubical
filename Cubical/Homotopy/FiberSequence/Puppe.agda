{-# OPTIONS --lossy-unification --safe #-}
module Cubical.Homotopy.FiberSequence.Puppe where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.Homotopy.Loopspace


open import Cubical.Homotopy.FiberSequence.Base
open import Cubical.Homotopy.CofiberSequence

open import Cubical.HITs.Susp.Base
open import Cubical.HITs.Susp.Properties

private
  variable
    ℓ : Level

puppeTotalIso : {B C : Pointed ℓ} (f : B →∙ C) →
  Σ[ H ∈ Iso (typ (fiber∙ (inclOfFiberFiberSeq f))) (typ (Ω C)) ]
  Iso.fun H  (pt (fiber∙ (inclOfFiberFiberSeq f))) ≡ (pt (Ω C))
Iso.fun (fst (puppeTotalIso f)) ((b' , q) , p) = (snd f) ⁻¹ ∙ cong (fst f) (p ⁻¹) ∙ q
Iso.inv (fst (puppeTotalIso {B = B} f)) p = (pt B , snd f ∙ p) , refl
Iso.sec (fst (puppeTotalIso f)) p = cong (snd f ⁻¹ ∙_) (lUnit (snd f ∙ p) ⁻¹) ∙ assoc (snd f ⁻¹) (snd f) p ∙ cong (_∙ p) (lCancel (snd f)) ∙ lUnit p ⁻¹
Iso.ret (fst (puppeTotalIso f)) ((b' , q) , p) =
  ΣPathP
  ((ΣPathP (p ⁻¹
         , toPathP (transportPathLemmaLeft (cong (fst f) (p ⁻¹))
                     (snd f ∙ Iso.fun (fst (puppeTotalIso f))
         ((b' , q) , p)) ∙ cong (cong (fst f) (p ⁻¹) ⁻¹ ∙_)
         (assoc (snd f) (snd f ⁻¹) (cong (fst f) (p ⁻¹) ∙ q)
                                      ∙ cong
                                      (_∙ (cong (fst f) (p ⁻¹) ∙ q))
                   (rCancel (snd f))) ∙ cong (cong (fst f) (p ⁻¹) ⁻¹ ∙_)
                   (lUnit (cong (fst f) (p ⁻¹) ∙ q) ⁻¹)
                   ∙ assoc (cong (fst f) (p ⁻¹) ⁻¹) (cong (fst f) (p ⁻¹)) q
                   ∙ cong (_∙ q) (lCancel (cong (fst f) (p ⁻¹)))
                   ∙ lUnit q ⁻¹)))
        , toPathP (transportPathLemmaLeft (p ⁻¹) refl ∙ rUnit p ⁻¹))
snd (puppeTotalIso f) = cong (snd f ⁻¹ ∙_) (lUnit _ ⁻¹) ∙ lCancel (snd f)

coPuppe-Iso∙ : {A B : Pointed ℓ} (f : A →∙ B)
  → Iso.fun (Iso-cofibInr-Susp f)
     (pt (cofiber∙ {B = cofiber∙ f} (inr , sym (push (pt A))))) ≡ (pt (Susp∙ (typ _)))
coPuppe-Iso∙ {A = A} f = merid (pt A) ⁻¹

coPuppe-≡ : {A B : Pointed ℓ} (f : A →∙ B)
  → (cofiber∙ {B = cofiber∙ f} (inr , sym (push (pt A))))
    ≡ (Susp∙ (typ A))
coPuppe-≡ f = ua∙ (isoToEquiv (Iso-cofibInr-Susp f)) (coPuppe-Iso∙ f)

copuppe-cofiber :
  {A B : Pointed ℓ} (f : A →∙ B) → CofiberSeq B (cofiber∙ f) (Susp∙ (typ A))
copuppe-cofiber {A = A} {B = B} f =
  transport (λ i → CofiberSeq B (cofiber∙ f) (coPuppe-≡ f i))
            (cofiber-CofiberSeq (inr , cong inr (snd f) ⁻¹ ∙ push (pt A) ⁻¹))

copuppe : {A B C : Pointed ℓ} → CofiberSeq A B C → CofiberSeq B C (Susp∙ (typ A))
copuppe {A = A} {B = B} {C = C} S = transport (λ i → CofiberSeq B (fst (CofiberSeq.eqCof S (~ i))) (Susp∙ (typ A)))
              (copuppe-cofiber (CofiberSeq.incl S))

-- corollaries
mutual
  copuppe-Cof : (n : ℕ) {A B C : Pointed ℓ} → CofiberSeq A B C
             → CofiberSeq (Susp∙^ n A) (Susp∙^ n B) (Susp∙^ n C)
  copuppe-Cof zero = λ x → x
  copuppe-Cof (suc n) {A = A} {B = B} {C = C} S =
    transport (λ i → CofiberSeq (Susp∙^ (suc n) A)
                                  (Susp∙^ (suc n) B)
                                  (Susp∙^-comm n {A = C} (~ i)))
                (copuppe (copuppe-Ext n S))


  copuppe-Dom : (n : ℕ) {A B C : Pointed ℓ} → CofiberSeq A B C
             → CofiberSeq (Susp∙^ n B) (Susp∙^ n C) (Susp∙^ (suc n) A)
  copuppe-Dom zero S = copuppe S
  copuppe-Dom (suc n) {A = A} {B = B} {C = C} S =
    transport (λ i → CofiberSeq (Susp∙^ (suc n) B)
                                  (Susp∙^ (suc n) C)
                                  (Susp∙^-comm (suc n) {A = A} (~ i)))
               (copuppe (copuppe-Cof (suc n) S))

  copuppe-Ext : (n : ℕ) {A B C : Pointed ℓ} → CofiberSeq A B C
             → CofiberSeq (Susp∙^ n C) (Susp∙^ (suc n) A) (Susp∙^ (suc n) B)
  copuppe-Ext zero S = copuppe (copuppe S)
  copuppe-Ext (suc n) {A = A} {B = B} {C = C} S =
    transport (λ i → CofiberSeq (Susp∙^ (suc n) C)
                                  (Susp∙^ (suc (suc n)) A)
                                  (Susp∙^-comm (suc n) {A = B} (~ i)))
               (copuppe (copuppe-Dom (suc n) S))

puppeFiberFiberCase : {B C : Pointed ℓ} (f : B →∙ C)
  → FiberSeq (Ω C) (fiber∙ f) B
puppeFiberFiberCase {B = B} {C = C} f =
  FiberIsoFiberSeq
  ( fst (puppeTotalIso f))
  ( snd (puppeTotalIso f))
  ( FiberFiberSeq
    ( inclOfFiberFiberSeq f))

isoForPuppe : {X Y Z : Pointed ℓ} (F : FiberSeq X Y Z)
              → Iso (typ (fiber∙ (FiberSeqProj F))) (typ X)
isoForPuppe F =
  J (λ Y p → Iso (typ (fiber∙ (FiberSeqProj F))) (typ Y))
    idIso
    (λ i → fst ((FiberSeq.eqFib F) (~ i)))

isoForPuppe∙ : {X Y Z : Pointed ℓ} (F : FiberSeq X Y Z)
               → Iso.fun (isoForPuppe F) (pt (fiber∙ (FiberSeqProj F))) ≡ pt X
isoForPuppe∙ F =
  J (λ Y p →
    Iso.fun (J (λ Y p → Iso (typ (fiber∙ (FiberSeqProj F))) (typ Y))
                idIso
                p)
    (pt (fiber∙ (FiberSeqProj F))) ≡ pt Y)
    (funExt⁻
       (cong (Iso.fun)
             (JRefl (λ Y p → Iso (typ (fiber∙ (FiberSeqProj F))) (typ Y))
                    idIso))
       (pt (fiber∙ (FiberSeqProj F))))
    λ i → fst ((FiberSeq.eqFib F) (~ i))

puppe : {X Y Z : Pointed ℓ} → FiberSeq X Y Z → FiberSeq (Ω Z) X Y
puppe {X = X} {Y = Y} {Z = Z} F =
  transport
  (λ i → FiberSeq (Ω Z) (fst (FiberSeq.eqFib F (~ i))) Y)
  (puppeFiberFiberCase (FiberSeqProj F))

-- needs tidying up
puppeProjFiberFiberCase : {B C : Pointed ℓ} (f : B →∙ C)
    → FiberSeqProj (puppeFiberFiberCase f) ≡ (fiberMap∙ f)
puppeProjFiberFiberCase f = transportRefl _

puppeProjEqFibIncl : {A B C : Pointed ℓ} (F : FiberSeq A B C)
    → FiberSeqProj (puppe F) ≡ FiberSeqIncl F
puppeProjEqFibIncl {A = A} {B = B} {C = C} F =
  J (λ Y p → FiberSeqProj (transport (λ i → FiberSeq (Ω C) (fst (p i)) B)
                                      (puppeFiberFiberCase (FiberSeqProj F)))
             ≡ (snd Y))
    (transportRefl _ ∙ transportRefl _)
    (λ i → FiberSeq.eqFib F (~ i))
