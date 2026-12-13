{-# OPTIONS --safe --lossy-unification #-}
module Cubical.Algebra.AbGroup.FinitePresentation.Classification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Nat renaming (_·_ to _·ℕ_ ; _+_ to _+ℕ_)
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Data.Sigma
open import Cubical.Data.Int
open import Cubical.Data.Bool
open import Cubical.Data.Fin as FinAlt using (isContrFin1)
open import Cubical.Data.Fin renaming (Fin to FinInd)
open import Cubical.Data.FinData
open import Cubical.Data.List renaming (length to len)
open import Cubical.HITs.SetQuotients as SQ renaming ([_] to [_]')
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.IntegerMatrix.Smith
open import Cubical.Algebra.CommRing.Instances.Int
open import Cubical.Algebra.CommRing.Base
open import Cubical.Algebra.Matrix.CommRingCoefficient
open import Cubical.Algebra.AbGroup.Instances.Pi
open import Cubical.Algebra.AbGroup.Instances.Int
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties
open import Cubical.Algebra.AbGroup.Instances.FreeAbGroup
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.AbGroup.FinitePresentation
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction
open import Cubical.Algebra.Group.QuotientGroup
open import Cubical.Data.Int.Properties
open import Cubical.Algebra.AbGroup.Instances.DirectProduct
open import Cubical.Algebra.IntegerMatrix.FreeAbGroupHom
open import Cubical.Algebra.AbGroup.Instances.Unit

open Coefficient ℤCommRing renaming (_⋆_ to _✦_)

private
  variable
    ℓ : Level
    ℓ' : Level

--------- Definition of a `Smith normal homomorphism' ---------
-- Definition of underlying function
smithFun : (n m : ℕ) (l : List ℤ)
  → ℤ[Fin (len l +ℕ n) ] .fst → ℤ[Fin (len l +ℕ m)] .fst
smithFun n m [] x _ = 0
smithFun n m (x ∷ xs) F =
  elimFin-alt {A = λ _ → ℤ}
    (x · F fzero)
    (smithFun n m xs (F ∘ fsuc))

-- Map as a homomorphism
smithHom : (n m : ℕ) (l : List ℤ)
  → AbGroupHom ℤ[Fin (len l +ℕ n) ] ℤ[Fin (len l +ℕ m) ]
fst (smithHom n m l) = smithFun n m l
snd (smithHom n m []) = trivGroupHom .snd
snd (smithHom n m (x ∷ xs)) =
  makeIsGroupHom λ f g → funExt
    (elimFin-alt
      (elimFin-altβ {m = len xs +ℕ m}
        (x · (f (0 , tt) + g (0 , tt)))
        (smithFun n m xs (λ x₁ → f (fsuc x₁) + g (fsuc x₁))) .fst
      ∙ ·DistR+ x (f fzero) (g fzero)
      ∙ cong₂ _+_ (sym (elimFin-altβ {m = len xs +ℕ m}
                        (x · f (0 , tt))
                        (smithFun n m xs (f ∘ fsuc)) .fst))
                  (sym (elimFin-altβ {m = len xs +ℕ m}
                        (x · g (0 , tt))
                        (smithFun n m xs (g ∘ fsuc)) .fst)))
    λ t → elimFin-altβ {m = len xs +ℕ m}
        (x · (f fzero + g fzero))
        (smithFun n m xs (λ x₁ → f (fsuc x₁) + g (fsuc x₁))) .snd t
         ∙ funExt⁻ (IsGroupHom.pres· (smithHom n m xs .snd)
                                     (f ∘ fsuc) (g ∘ fsuc)) t
         ∙ cong₂ _+_
             (sym (elimFin-altβ {m = len xs +ℕ m}
                        (x · f (0 , tt))
                        (smithFun n m xs (f ∘ fsuc)) .snd t))
             (sym (elimFin-altβ {m = len xs +ℕ m}
                        (x · g (0 , tt))
                        (smithFun n m xs (g ∘ fsuc)) .snd t)))

smithFunPres0 : (n m : ℕ) (xs : List ℤ) (t : _)
  → smithFun n m xs (λ _ → pos 0) t ≡ 0
smithFunPres0 n m [] (x , w) = refl
smithFunPres0 n m (x ∷ xs) (zero , s) =
  cong (λ G → elimFin-alt {m = len xs +ℕ m} {A = λ _ → ℤ}
                  (x · pos 0) G (zero , s))
       (funExt (smithFunPres0 n m xs))
  ∙ elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ}
                 (x · 0) (λ _ → 0) .fst
  ∙ ·Comm x (pos 0)
smithFunPres0 n m (x ∷ xs) (suc t , s) =
    cong (λ G → elimFin-alt {m = len xs +ℕ m} {A = λ _ → ℤ}
                  (x · pos 0) G (suc t , s))
      (funExt (smithFunPres0 n m xs))
  ∙ cong (elimFin-alt {m = len xs +ℕ m} {A = λ _ → ℤ}
           (x · 0) (λ _ → 0))
           (Fin≡ {m = suc (len xs +ℕ m)} (suc t , s) (fsuc (t , s)) refl)
  ∙ elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ}
                 (x · 0) (λ _ → 0) .snd (t , s)


-- Matℤ≅HomGroup⁻¹ takes Smith normal maps to to Smith normal matrices
Matℤ≅HomGroup⁻¹-presSmith : (n m : ℕ) (l : List ℤ)
  → Iso.inv (Matℤ≅HomGroup _ _ .fst) (smithHom n m l) ≡ smithMat l n m
Matℤ≅HomGroup⁻¹-presSmith n m [] = refl
Matℤ≅HomGroup⁻¹-presSmith n m (x ∷ xs) i zero zero =
  (elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ}
    (x · pos 1) (smithFun n m xs (λ x₁ → pos 0)) .fst
   ∙ ·Comm x (pos 1)) i
Matℤ≅HomGroup⁻¹-presSmith n m (x ∷ xs) i zero (suc b) =
  (elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ}
    (x · pos 1)
    (smithFun n m xs (λ x₁ → pos 0)) .snd (FinData→Fin (len xs +ℕ m) b)
   ∙ smithFunPres0 n m xs (FinData→Fin (len xs +ℕ m) b)) i
Matℤ≅HomGroup⁻¹-presSmith n m (x ∷ xs) i (suc a) zero =
   (elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ} (x · pos 0)
                 (smithFun n m xs
                 (ℤFinGenerator {n = suc (len xs +ℕ n)}
                   (fsuc (FinData→Fin (len xs +ℕ n) a)) ∘ fsuc)) .fst
  ∙ ·Comm x (pos 0)) i
Matℤ≅HomGroup⁻¹-presSmith n m (x ∷ xs) i (suc a) (suc b) =
  (elimFin-altβ {m = len xs +ℕ m} {A = λ _ → ℤ} (x · pos 0)
                 (smithFun n m xs
                 (ℤFinGenerator {n = suc (len xs +ℕ n)}
                   (fsuc (FinData→Fin (len xs +ℕ n) a)) ∘ fsuc)) .snd
                    (FinData→Fin (len xs +ℕ m) b)
  ∙ cong (λ G → smithFun n m xs G (FinData→Fin (len xs +ℕ m) b))
         (funExt (λ s →
           sym (ℤFinGenerator-fsuc
                (len xs +ℕ n) (FinData→Fin (len xs +ℕ n) a) s)))
  ∙ funExt⁻ (funExt⁻ (Matℤ≅HomGroup⁻¹-presSmith n m xs) a) b) i

-- Other direction
Matℤ≅HomGroup-presSmith : (n m : ℕ) (l : List ℤ)
  → Iso.fun (Matℤ≅HomGroup _ _ .fst) (smithMat l n m) ≡ smithHom n m l
Matℤ≅HomGroup-presSmith n m l =
  sym (cong (Iso.fun (Matℤ≅HomGroup _ _ .fst) )
            (Matℤ≅HomGroup⁻¹-presSmith n m l))
  ∙ Iso.sec (Matℤ≅HomGroup _ _ .fst) (smithHom n m l)

-------- Goal : ℤ[Fin]/ImSmith ≅ ℤᵐ × ℤ/a₁ × ... × ℤ/aₙ --------
-- Definition of ℤᵐ × ℤ/a₁ × ... × ℤ/aₙ
FPGroupNormalForm : (m : ℤ) → List ℤ → AbGroup ℓ-zero
FPGroupNormalForm m [] = dirProdAbIt (abs m) ℤAbGroup
FPGroupNormalForm m (x ∷ xs) =
  dirProdAb (ℤAbGroup/' x) (FPGroupNormalForm m xs)

-- Alternative definition using other defintion of ℤ/ k
FPGroupNormalForm' : (m : ℤ) → List ℤ → AbGroup ℓ-zero
FPGroupNormalForm' m [] = dirProdAbIt (abs m) ℤAbGroup
FPGroupNormalForm' m (x ∷ xs) =
  dirProdAb (ℤAbGroup/ (abs x)) (FPGroupNormalForm' m xs)

-- The two definitions agree
FPGroupNormalForm≅FPGroupNormalForm' : (m : ℤ) (l : List ℤ)
  → AbGroupIso (FPGroupNormalForm m l) (FPGroupNormalForm' m l)
FPGroupNormalForm≅FPGroupNormalForm' m [] = idGroupIso
FPGroupNormalForm≅FPGroupNormalForm' m (x ∷ l) =
  GroupIsoDirProd (ℤAbGroup/≅ℤAbGroup/' x)
                  (FPGroupNormalForm≅FPGroupNormalForm' m l)

-- ℤ[Fin m+1] → ℤ/k × ℤ/Im(SmithHom)
ℤ[Fin]→ℤAbGroup/'×ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : ℤ)
  → AbGroupHom (ℤ[Fin suc (len l +ℕ m) ])
                (dirProdAb (ℤAbGroup/' x)
                           (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l))
fst (ℤ[Fin]→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x) F = [ F fzero ]' , [ F ∘ fsuc ]'
snd (ℤ[Fin]→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x) = makeIsGroupHom (λ F G → refl)

ℤ[Fin]/ImSmith→ℤAbGroup/'×ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : _)
  → AbGroupHom (ℤ[Fin suc (len l +ℕ m) ] /Im smithHom n m (x ∷ l))
      (dirProdAb (ℤAbGroup/' x)
                 (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l))
ℤ[Fin]/ImSmith→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x =
  /ImElim (smithHom n m (x ∷ l)) (ℤ[Fin]→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)
    (Σ≡Prop (λ _ → isPropIsGroupHom _ _)
      (funExt λ F → ΣPathP (cong [_]' ((elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
        (x · F fzero) (smithFun n m l (F ∘ fsuc)) .fst))
        ∙ eq/ _ _ ∣ F fzero , sym (ℤ·≡· x (F fzero)) ∣₁
      , cong [_]' (funExt (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
        (x · F fzero) (smithFun n m l (F ∘ fsuc)) .snd))
      ∙ eq/ _ _ ∣ (F ∘ fsuc) , refl ∣₁)))

ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : _)
  → AbGroupHom (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l)
                (ℤ[Fin (suc (len l +ℕ m)) ] /Im smithHom n m (x ∷ l))
ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith n m l x = /ImElim _ ϕ main
  where
  ϕ : AbGroupHom ℤ[Fin len l +ℕ m ]
                   (ℤ[Fin suc (len l +ℕ m) ] /Im smithHom n m (x ∷ l))
  fst ϕ f = [ elimFin-alt 0 f ]'
  snd ϕ = makeIsGroupHom λ f g → cong [_]'
          (funExt (elimFin-alt
            (elimFin-altβ {m = len l +ℕ m} (pos 0) (λ x → f x + g x) .fst
          ∙ cong₂ _+_ (sym (elimFin-altβ {m = len l +ℕ m} (pos 0) f .fst))
                      (sym (elimFin-altβ {m = len l +ℕ m} (pos 0) g .fst)))
          λ r → elimFin-altβ {m = len l +ℕ m} (pos 0) (λ x → f x + g x) .snd r
              ∙ cong₂ _+_ (sym (elimFin-altβ {m = len l +ℕ m} (pos 0) f .snd r))
                          (sym (elimFin-altβ {m = len l +ℕ m} (pos 0) g .snd r))))

  main : compGroupHom (smithHom n m l) ϕ ≡ trivGroupHom
  main = Σ≡Prop (λ _ → isPropIsGroupHom _ _)
    (funExt λ t → eq/ _ _ ∣ (elimFin-alt 0 t)
     , (funExt (elimFin-alt
       (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
         (x · elimFin-alt {m = len l +ℕ n} {A = λ _ → ℤ} (pos 0) t (0 , tt))
         (smithFun n m l
           (λ x₁ → elimFin-alt {m = len l +ℕ n} {A = λ _ → ℤ}
                     (pos 0) t (fsuc x₁))) .fst
      ∙ cong (x ·_) (elimFin-altβ {m = len l +ℕ n} {A = λ _ → ℤ} (pos 0) t .fst)
      ∙ ·Comm x 0
      ∙ sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
               (pos 0) (smithFun n m l t) .fst))
     λ s → elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
           (x · elimFin-alt {m = len l +ℕ n} {A = λ _ → ℤ} (pos 0) t (0 , tt))
           (smithFun n m l (λ x₁ → elimFin-alt {m = len l +ℕ n} {A = λ _ → ℤ}
                                      (pos 0) t (fsuc x₁))) .snd s
          ∙ cong (λ w → smithFun n m l w s)
                 (funExt (elimFin-altβ {m = len l +ℕ n} {A = λ _ → ℤ}
                           (pos 0) t .snd))
          ∙ sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
                   (pos 0) (smithFun n m l t) .snd s))) ∣₁)

ℤAbGroup/'→ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : _)
  → AbGroupHom (ℤAbGroup/' x)
                (ℤ[Fin (suc (len l +ℕ m)) ] /Im smithHom n m (x ∷ l))
ℤAbGroup/'→ℤ[Fin]/ImSmith n m l x = /ImElim _ ϕ mainEq
  where
  ϕ : AbGroupHom ℤAbGroup (ℤ[Fin (suc (len l +ℕ m)) ] /Im smithHom n m (x ∷ l))
  fst ϕ x = [ elimFin-alt x (λ _ → 0) ]'
  snd ϕ = makeIsGroupHom λ x y →
    cong [_]' (funExt (elimFin-alt
    (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} (x + y) (λ _ → pos 0) .fst
    ∙ cong₂ _+_
       (sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} x (λ _ → 0) .fst))
       (sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} y (λ _ → 0) .fst)))
       λ s → elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} (x + y) (λ _ → pos 0)
            .snd s
           ∙ cong₂ _+_
       (sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} x (λ _ → 0) .snd s))
       (sym (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} y (λ _ → 0) .snd s))))

  mainEq : compGroupHom (multₗHom ℤAbGroup x) ϕ ≡ trivGroupHom
  mainEq = Σ≡Prop (λ _ → isPropIsGroupHom _ _)
    (funExt λ w → eq/ _ _ ∣ elimFin-alt w (λ _ → 0)
      , cong₂ elimFin-alt
         (cong (x ·_)
           (elimFin-altβ {m = len l +ℕ n} {A = λ _ → ℤ} w (λ _ → pos 0) .fst))
         (cong (smithFun n m l)
           (funExt
             (elimFin-altβ {m = len l +ℕ n} {A = λ _ → ℤ} w (λ _ → pos 0) .snd))
           ∙ funExt (smithFunPres0 n m l))
      ∙ cong₂ elimFin-alt (ℤ·≡· x w) refl ∣₁)

ℤAbGroup/'×ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : _)
  → AbGroupHom (dirProdAb (ℤAbGroup/' x) (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l))
                (ℤ[Fin (suc (len l +ℕ m)) ] /Im smithHom n m (x ∷ l))
fst (ℤAbGroup/'×ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith n m l x) (a , b) =
  AbGroupStr._+_ (snd ((ℤ[Fin (suc (len l +ℕ m)) ] /Im smithHom n m (x ∷ l))))
    (ℤAbGroup/'→ℤ[Fin]/ImSmith n m l x .fst a)
    (ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith n m l x .fst b)
snd (ℤAbGroup/'×ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith n m l x) = makeIsGroupHom
  (uncurry (SQ.elimProp2 (λ _ _ → isPropΠ λ _ → squash/ _ _)
    λ a b → uncurry (SQ.elimProp2 (λ _ _ → squash/ _ _)
      λ c d → cong [_]' (funExt λ s
        → elimFin-alt++ (len l +ℕ m) (a + c) 0 (λ _ → 0) (λ x → b x + d x) s
        ∙ cong (λ w → elimFin-alt {m = len l +ℕ m} {A = λ _ → ℤ}
                        (a + c) w s)
                        (funExt (λ s
                        → +Comm (pos 0) (b s + d s)
                        ∙ (λ _ → b s + d s)
                        ∙ cong₂ _+_ (+Comm (b s) 0) (+Comm (d s) 0)))
        ∙ sym (elimFin-alt++ (len l +ℕ m) a c (λ x → 0 + b x) (λ x → 0 + d x) s)
        ∙ sym (cong₂ _+_ (elimFin-alt++ (len l +ℕ m) a 0 (λ _ → 0) b s)
                         (elimFin-alt++ (len l +ℕ m) c 0 (λ _ → 0) d s))))))

ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith : (n m : ℕ) (l : List ℤ) (x : _)
  → AbGroupIso (ℤ[Fin suc (len l +ℕ m) ] /Im smithHom n m (x ∷ l))
                (dirProdAb (ℤAbGroup/' x)
                           (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l))
Iso.fun (fst (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)) =
  fst (ℤ[Fin]/ImSmith→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)
Iso.inv (fst (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)) =
  fst (ℤAbGroup/'×ℤ[Fin]/ImSmith→ℤ[Fin]/ImSmith n m l x)
Iso.sec (fst (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)) =
  uncurry (SQ.elimProp (λ _ → isPropΠ λ _ → isSetΣ squash/ (λ _ → squash/) _ _)
    λ a → SQ.elimProp (λ _ → isSetΣ squash/ (λ _ → squash/) _ _)
      λ b → ΣPathP (cong [_]'
        (cong₂ _+_
         (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} a (λ _ → pos 0) .fst)
         (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} (pos 0) b .fst))
        , cong [_]' (funExt λ s → cong₂ _+_
            (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} a (λ _ → pos 0) .snd s)
            (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ} (pos 0) b .snd s)
          ∙ +Comm 0 (b s))))
Iso.ret (fst (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)) =
  SQ.elimProp (λ _ → squash/ _ _)
  λ f → cong [_]' (funExt
    (elimFin-alt
      (cong₂ _+_ (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
                  (f fzero) (λ _ → pos 0) .fst)
                 (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
                  0 (f ∘ fsuc) .fst))
      λ s → cong₂ _+_
              (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
                  (f fzero) (λ _ → pos 0) .snd s)
              (elimFin-altβ {m = len l +ℕ m} {A = λ _ → ℤ}
                  0 (f ∘ fsuc) .snd s)
            ∙ +Comm 0 (f (fsuc s))))
snd (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x) =
  ℤ[Fin]/ImSmith→ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x .snd

-- ℤ[Fin]/ImSmith ≅ ℤᵐ × ℤ/a₁ × ... × ℤ/aₙ
FPGroupNormalFormIso : (n m : ℕ) (l : List ℤ)
  → AbGroupIso (ℤ[Fin (len l +ℕ m) ] /Im smithHom n m l)
                (FPGroupNormalForm (pos m) l)
FPGroupNormalFormIso n m [] = compGroupIso (invGroupIso (trivialRelIso _
    λ f g → PT.rec (isSetΠ (λ _ → isSetℤ) _ _)
    (uncurry λ s t → funExt λ x
      → sym (cong (g x +_) (+Comm (f x) (- g x))
      ∙ +Assoc (g x) (- g x) (f x)
      ∙ cong₂ _+_ (AbGroupStr.+InvR (snd ℤAbGroup) (g x)) refl
      ∙ +Comm 0 (f x))
      ∙ sym (cong (g x +_) (funExt⁻ t x))))) (ℤ[Fin]≅ℤᵐ m)
FPGroupNormalFormIso n m (x ∷ l) =
  compGroupIso (ℤ[Fin]/ImSmith≅ℤAbGroup/'×ℤ[Fin]/ImSmith n m l x)
               (GroupIsoDirProd idGroupIso (FPGroupNormalFormIso n m l))

-- G ≅ ℤᵐ × ℤ/a₁ × ... × ℤ/aₙ for any Finitely presented group
module _ {ℓ} {G : AbGroup ℓ} (fpG : FinitePresentation G) where
  private
    open FinitePresentation fpG
    S = smith (Iso.inv (fst (Matℤ≅HomGroup nRels nGens)) rels)
    M = Iso.inv (fst (Matℤ≅HomGroup nRels nGens)) rels
    open Smith S
    open Sim sim
    open SimRel simrel
    open isSmithNormal isnormal

    L = transMatL
    L⁻ = isInvTransL .fst

    R = transMatR
    R⁻ = isInvTransR .fst

    T = result

    LMR≡T : L ✦ M ✦ R ≡ T
    LMR≡T = sym transEq

    M≡L⁻TR⁻ : M ≡ L⁻ ✦ T ✦ R⁻
    M≡L⁻TR⁻ =
      M                          ≡⟨ sym (⋆lUnit M) ⟩
      𝟙 ✦ M                     ≡⟨ (λ i → ⋆rUnit (isInvTransL .snd .snd (~ i) ✦ M) (~ i)) ⟩
      (L⁻ ✦ L) ✦ M ✦ 𝟙          ≡⟨ cong₂ _✦_ (sym (⋆Assoc L⁻ L M)) (sym (isInvTransR .snd .fst)) ⟩
      L⁻ ✦ (L ✦ M) ✦ (R ✦ R⁻)   ≡⟨  (⋆Assoc (L⁻ ✦ (L ✦ M)) R R⁻)  ⟩
      L⁻ ✦ (L ✦ M) ✦ R ✦ R⁻     ≡⟨ cong (_✦ R⁻) (sym (⋆Assoc L⁻ (L ✦ M) R)) ⟩
      (L⁻ ✦ ((L ✦ M) ✦ R)) ✦ R⁻ ≡⟨ cong (λ X → (L⁻ ✦ X) ✦ R⁻) LMR≡T ⟩
      L⁻ ✦ T ✦ R⁻ ∎

    ϕₘ : AbGroupHom ℤ[Fin nRels ] ℤ[Fin nGens ]
    ϕₘ = Iso.fun (fst (Matℤ≅HomGroup nRels nGens)) T

    ϕₗ : AbGroupEquiv ℤ[Fin nRels ] ℤ[Fin nRels ]
    fst (fst ϕₗ) = fst (Iso.fun (fst (Matℤ≅HomGroup nRels nRels)) L⁻)
    snd (fst ϕₗ) =
      Matℤ≅HomGroupInv nRels L⁻
        (L , isInvTransL .snd .snd , isInvTransL .snd .fst)
    snd ϕₗ = snd (Iso.fun (fst (Matℤ≅HomGroup nRels nRels)) L⁻)

    ϕᵣ : AbGroupEquiv ℤ[Fin nGens ] ℤ[Fin nGens ]
    fst (fst ϕᵣ) = fst (Iso.fun (fst (Matℤ≅HomGroup nGens nGens)) R⁻)
    snd (fst ϕᵣ) =
      Matℤ≅HomGroupInv nGens R⁻
        (R , isInvTransR .snd .snd , isInvTransR .snd .fst)
    snd ϕᵣ = snd (Iso.fun (fst (Matℤ≅HomGroup nGens nGens)) R⁻)

    ϕₘ≡ : (ℤ[Fin nGens ] /Im ϕₘ)
        ≡ (ℤ[Fin (len (divs .fst) +ℕ colNull) ]
          /Im smithHom rowNull colNull (divs .fst))
    ϕₘ≡ = (λ i → ℤ[Fin colEq (~ i) ]
                 /Im Iso.fun (Matℤ≅HomGroup _ _ .fst) (matEq (~ i)))
        ∙ cong (ℤ[Fin (len (divs .fst) +ℕ colNull) ] /Im_)
               (Matℤ≅HomGroup-presSmith rowNull colNull (divs .fst))

    rels≡ : rels ≡ compGroupHom (GroupEquiv→GroupHom ϕₗ)
                   (compGroupHom ϕₘ (GroupEquiv→GroupHom ϕᵣ))
    rels≡ = sym (Iso.sec (fst (Matℤ≅HomGroup nRels nGens)) rels)
          ∙ cong (Iso.fun (fst (Matℤ≅HomGroup nRels nGens)))
                 M≡L⁻TR⁻
          ∙ Matℤ≅HomGroupPresMult nRels nGens nGens (L⁻ ✦ T) R⁻
          ∙ cong (λ F → compGroupHom F (GroupEquiv→GroupHom ϕᵣ))
                 (Matℤ≅HomGroupPresMult nRels nRels nGens L⁻ T)
          ∙ Σ≡Prop (λ _ → isPropIsGroupHom _ _) refl

  -- main
  isFP→isFPGroupNormalForm :
    Σ[ l ∈ List ℤ ] Σ[ n ∈ ℕ ] (AbGroupIso G (FPGroupNormalForm' (pos n) l))
  fst isFP→isFPGroupNormalForm = divs .fst
  fst (snd isFP→isFPGroupNormalForm) = colNull
  snd (snd isFP→isFPGroupNormalForm) =
    compGroupIso fpiso
      (compGroupIso {G = _} {H = AbGroup→Group (ℤ[Fin nGens ] /Im ϕₘ)}
        (Hom/ImIso rels ϕₘ
          (GroupEquiv→GroupIso ϕₗ) (GroupEquiv→GroupIso (invGroupEquiv ϕᵣ))
          λ t → sym (retEq (fst ϕᵣ) _)
                ∙ cong (fst (Iso.fun (fst (Matℤ≅HomGroup nGens nGens)) R))
                       (sym (funExt⁻ (cong fst rels≡) t)))
          (compGroupIso (GroupEquiv→GroupIso
            (invEq (AbGroupPath (ℤ[Fin nGens ] /Im ϕₘ)
              ((ℤ[Fin (len (divs .fst) +ℕ colNull) ]
              /Im smithHom rowNull colNull (divs .fst)))) ϕₘ≡))
              (compGroupIso (FPGroupNormalFormIso _ _ _)
                (FPGroupNormalForm≅FPGroupNormalForm' _ _))))

open FinitePresentation

-- Induction principle for finitely presented abelian groups
indFP : (P : AbGroup₀ → Type ℓ) → (∀ A → isProp (P A))
   → (∀ n → P (ℤAbGroup/ n))
   → (∀ H K → P H → P K → P (dirProdAb H K))
   → (∀ A → isFinitelyPresented A → (P A))
indFP P pr bas prod A = PT.rec (pr A)
  λ FP → subst P (AbGroupPath _ _ .fst
          (GroupIso→GroupEquiv
            (invGroupIso (isFP→isFPGroupNormalForm FP .snd .snd))))
              (main _ _)
 where
 lem : AbGroupEquiv (ℤAbGroup/ 1) (UnitAbGroup {ℓ-zero})
 fst lem = isContr→Equiv FinAlt.isContrFin1 (tt* , (λ {tt* → refl}))
 snd lem = makeIsGroupHom λ _ _ → refl

 main : (l : List ℤ) (n : ℕ) → P (FPGroupNormalForm' (pos n) l)
 main [] zero = subst P (AbGroupPath _ _ .fst lem) (bas 1)
 main [] (suc n) = prod _ _ (bas 0) (main [] n)
 main (x ∷ l) n = prod _ _ (bas (abs x)) (main l n)

indFP' : (P : AbGroup ℓ' → Type ℓ) → (∀ A → isProp (P A))
   → (∀ n G → AbGroupIso G (ℤAbGroup/ n) → P G)
   → (∀ H K → P H → P K → P (dirProdAb H K))
   → (∀ A → isFinitelyPresented A → (P A))
indFP' {ℓ'} {ℓ} P prop bas prod A fpA = PT.rec (prop A) main fpA
  where
    open IsGroupHom
    open Iso

    LiftGroup : AbGroup ℓ-zero → AbGroup ℓ'
    LiftGroup G = dirProdAb G (UnitAbGroup {ℓ'})     -- Owen's trick

    LiftGroupIso : (G : AbGroup ℓ-zero) → AbGroupIso G (LiftGroup G)
    LiftGroupIso G .fst = invIso rUnit*×Iso
    LiftGroupIso G .snd .pres· _ _ = refl
    LiftGroupIso G .snd .pres1 = refl
    LiftGroupIso G .snd .presinv _ = refl

    LiftDirProdIso : (H K : AbGroup ℓ-zero)
      → AbGroupIso (LiftGroup (dirProdAb H K)) (dirProdAb (LiftGroup H) (LiftGroup K))
    LiftDirProdIso H K .fst .fun ((h , k) , _) = (h , tt*) , (k , tt*)
    LiftDirProdIso H K .fst .inv ((h , _) , (k , _)) = (h , k) , tt*
    LiftDirProdIso H K .fst .sec ((h , _) , (k , _)) = refl
    LiftDirProdIso H K .fst .ret ((h , k) , _) = refl
    LiftDirProdIso H K .snd .pres· _ _ = refl
    LiftDirProdIso H K .snd .pres1 = refl
    LiftDirProdIso H K .snd .presinv _ = refl

    P' : AbGroup ℓ-zero → Type _
    P' B = P (LiftGroup B)

    main : FinitePresentation A → P A
    main pr = subst P
        (fst (AbGroupPath _ _)
         (GroupIso→GroupEquiv (invGroupIso (compGroupIso (pr .fpiso) (LiftGroupIso _))))) res -- res A (invGroupIso (pr .fpiso))
      where
        open FinitePresentation

        A0 : AbGroup ℓ-zero
        A0 = ℤ[Fin (nGens pr) ] /Im (rels pr)

        fpA0 : isFinitelyPresented A0
        fpA0 = ∣ x ∣₁
          where
            x : FinitePresentation A0
            x .nGens = pr .nGens
            x .nRels = pr .nRels
            x .rels = pr .rels
            x .fpiso = idGroupIso

        res : P' (ℤ[Fin (nGens pr) ] /Im (rels pr))
        res = indFP P'
          (λ B → prop _)
          (λ n → bas n (LiftGroup (ℤAbGroup/ n)) (invGroupIso (LiftGroupIso (ℤAbGroup/ n))))
          (λ H K pH pK →
            subst P
              (fst (AbGroupPath _ _) (GroupIso→GroupEquiv (invGroupIso (LiftDirProdIso H K))))
              (prod (LiftGroup H) (LiftGroup K) pH pK))
          (ℤ[Fin (nGens pr) ] /Im (rels pr)) fpA0
