{-# OPTIONS --safe --lossy-unification #-}
module Cubical.Algebra.IntegerMatrix.FreeAbGroupHom where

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

open Coefficient ℤCommRing renaming (_⋆_ to _✦_)

-- abbreviations
module _ (n m : ℕ) where
  Matℤ : Type
  Matℤ = Mat n m

  MatℤGr : AbGroup ℓ-zero
  MatℤGr = ΠAbGroup {X = Fin n} λ _ → ΠAbGroup {X = Fin m} λ _ → ℤAbGroup

  Matℤ'Gr : AbGroup ℓ-zero
  Matℤ'Gr =
    ΠAbGroup {X = FinInd n}
      λ _ → ΠAbGroup {X = FinInd m} λ _ → ℤAbGroup

  Matℤ' : Type
  Matℤ' = fst Matℤ'Gr

  -- todo: unify Matℤ' and matℤ when only one version of Fin is used in library
  -- for now, we need the following iso:

  Matℤ≅Matℤ' : AbGroupIso MatℤGr Matℤ'Gr
  fst Matℤ≅Matℤ' =
    compIso (domIso (FinDataIsoFin n))
      (codomainIso (domIso (FinDataIsoFin m)))
  snd Matℤ≅Matℤ' =
    makeIsGroupHom λ f g → refl

-- Hom(ℤ[Fin n],ℤ[Fin m]) ≅ matℤ' n m
module _ (n m : ℕ) where
  FreeHom→Matrix : (ℤ[Fin n ] .fst → ℤ[Fin m ] .fst) → Matℤ' n m
  FreeHom→Matrix F x y = F (ℤFinGenerator {n = n} x) y

  Matrix→FreeHom : Matℤ' n m → ((FinInd n → ℤ) → (FinInd m → ℤ))
  Matrix→FreeHom M F x = sumFinℤ {n = n} (λ y → F y · M y x)

  FreeHom→MatrixHom : AbGroupHom (HomGroup (AbGroup→Group ℤ[Fin n ]) ℤ[Fin m ])
                                  (Matℤ'Gr n m)
  fst FreeHom→MatrixHom F = FreeHom→Matrix (fst F)
  snd FreeHom→MatrixHom = makeIsGroupHom λ _ _ → refl

  Matrix→FreeHomHom : AbGroupHom (Matℤ'Gr n m)
                        (HomGroup (AbGroup→Group ℤ[Fin n ]) ℤ[Fin m ])
  fst (fst Matrix→FreeHomHom F) = Matrix→FreeHom F
  snd (fst Matrix→FreeHomHom F) =
    makeIsGroupHom λ f g
      → funExt λ r → cong (sumFinℤ {n = n})
           (funExt (λ y → CommRingStr.·DistL+ (snd ℤCommRing) (f y) (g y) (F y r)))
           ∙ sumFinℤHom {n = n} (λ y → f y · F y r) (λ y → g y · F y r)
  snd Matrix→FreeHomHom = makeIsGroupHom λ F G
    → Σ≡Prop (λ _ → isPropIsGroupHom _ _)
        (funExt λ g → funExt λ x
          → cong (sumFinℤ {n = n})
             (funExt (λ y → CommRingStr.·DistR+ (snd ℤCommRing) (g y) (F y x) (G y x)))
               ∙ sumFinℤHom {n = n} (λ y → g y · F y x) (λ y → g y · G y x))

  FreeHom→Matrix→FreeHom :
       compGroupHom Matrix→FreeHomHom (FreeHom→MatrixHom) ≡ idGroupHom
  FreeHom→Matrix→FreeHom =
    Σ≡Prop (λ _ → isPropIsGroupHom _ _)
      (funExt λ F → funExt λ x → funExt λ y
        → sym (isGeneratorℤFinGenerator' {n = n} (λ w → F w y) x))

  Matrix→FreeHom→Matrix :
       compGroupHom FreeHom→MatrixHom Matrix→FreeHomHom
     ≡ idGroupHom
  Matrix→FreeHom→Matrix =
    Σ≡Prop (λ _ → isPropIsGroupHom _ _)
     (funExt λ F → Σ≡Prop (λ _ → isPropIsGroupHom _ _)
       (funExt λ g → funExt λ y
         → funExt⁻ (cong fst (lem F y)) g))
    where
    module _ (F : AbGroupHom (ℤ[Fin n ]) ℤ[Fin m ]) (y : FinInd m) where
      F' : AbGroupHom ℤ[Fin n ] ℤAbGroup
      fst F' r = F .fst r y
      snd F' = makeIsGroupHom λ f g
        → funExt⁻ (IsGroupHom.pres· (F .snd) f g) y

      G' : AbGroupHom ℤ[Fin n ] ℤAbGroup
      fst G' r = Matrix→FreeHom (FreeHom→Matrix (fst F)) r y
      snd G' = makeIsGroupHom λ f g
        → funExt⁻ (IsGroupHom.pres·
                  (Matrix→FreeHomHom .fst
                    (FreeHom→Matrix (fst F)) .snd) f g) y

      lem : G' ≡ F'
      lem = agreeOnℤFinGenerator→≡ {n = n}
        λ t → sym (isGeneratorℤFinGenerator' {n = n}
                    (λ s → fst F (ℤFinGenerator {n = n} s) y) t)

  Matℤ'≅HomGroup : AbGroupIso (Matℤ'Gr n m)
                              (HomGroup (AbGroup→Group ℤ[Fin n ]) ℤ[Fin m ])
  Iso.fun (fst Matℤ'≅HomGroup) = Matrix→FreeHomHom .fst
  Iso.inv (fst Matℤ'≅HomGroup) = FreeHom→MatrixHom .fst
  Iso.sec (fst Matℤ'≅HomGroup) f =
    funExt⁻ (cong fst Matrix→FreeHom→Matrix) f
  Iso.ret (fst Matℤ'≅HomGroup) f =
    funExt⁻ (cong fst FreeHom→Matrix→FreeHom) f
  snd Matℤ'≅HomGroup = Matrix→FreeHomHom .snd

  -- main iso
  Matℤ≅HomGroup : AbGroupIso (MatℤGr n m)
                             (HomGroup (AbGroup→Group ℤ[Fin n ]) ℤ[Fin m ])
  Matℤ≅HomGroup = compGroupIso (Matℤ≅Matℤ' n m) Matℤ'≅HomGroup

-- Iso sends matrix multiplication to composition of homomorphisms
Matℤ≅HomGroupPresMult : (n m k : ℕ) (G : MatℤGr n m .fst) (H : MatℤGr m k .fst)
  → Iso.fun (fst (Matℤ≅HomGroup n k)) (G ✦ H)
  ≡ compGroupHom (Iso.fun (fst (Matℤ≅HomGroup n m)) G)
                 (Iso.fun (fst (Matℤ≅HomGroup m k)) H)
Matℤ≅HomGroupPresMult n m k G H = Σ≡Prop (λ _ → isPropIsGroupHom _ _)
  (funExt λ F → funExt λ x
  → cong (sumFinℤ {n = n})
     (funExt λ r →
        (cong (F r ·_)
          ((cong (foldrFin {n = m} _+_ (pos 0))
            (funExt λ s
            → cong₂ _·_ (cong (G (Fin→FinData n r))
                          (sym (retFin m s)))
                         (cong (λ t → H t (Fin→FinData k x))
                          (sym (retFin m s)))))
        ∙ (λ i → sumFinℤ≡foldrFin {n = m}
                        (λ j → G (Fin→FinData n r) (Fin→FinData m j)
                              · H (Fin→FinData m j) (Fin→FinData k x)) (~ i))))
       ∙ sumFinℤMult {n = m} (F r) ((λ j →
         G (Fin→FinData n r) (Fin→FinData m j) ·
         H (Fin→FinData m j) (Fin→FinData k x)))
      ∙ cong (sumFinℤ {n = m}) (funExt λ w →
         ·Assoc (F r)
                (G (Fin→FinData n r) (Fin→FinData m w))
                (H (Fin→FinData m w) (Fin→FinData k x))
         ∙ ·Comm (F r · G (Fin→FinData n r) (Fin→FinData m w))
                 (H (Fin→FinData m w) (Fin→FinData k x))))
  ∙ sumFinℤSwap {n = n} {m}
    (λ r y → H (Fin→FinData m y) (Fin→FinData k x)
           · (F r · G (Fin→FinData n r) (Fin→FinData m y)))
  ∙ cong (sumFinℤ {n = m}) (funExt λ w →
      sym (sumFinℤMult {n = n}
            (H (Fin→FinData m w) (Fin→FinData k x))
            (λ y → F y · G (Fin→FinData n y) (Fin→FinData m w)))
      ∙ ·Comm (H (Fin→FinData m w) (Fin→FinData k x))
              (sumFinℤ {n = n}
                (λ y → F y · G (Fin→FinData n y) (Fin→FinData m w)))))

-- Matℤ≅HomGroup sends 𝟙 to the identity map
Matℤ≅HomGroupPres𝟙 : (n : ℕ)
  → Iso.fun (fst (Matℤ≅HomGroup n n)) 𝟙 ≡ idGroupHom
Matℤ≅HomGroupPres𝟙 n = Σ≡Prop (λ _ → isPropIsGroupHom _ _)
  (funExt λ g → funExt (λ a → cong (sumFinℤ {n = n})
    (funExt (λ y → cong (g y ·_)
      ((λ i → 𝟙 (Fin→FinData n y) (Fin→FinData n a))
      ∙ cong (if_then 1 else 0)
             (==-comm _ _
             ∙ sym (lem2 y a (fst y ≟ᵗ fst a))) ∙ lem n a y)))
    ∙ sym (isGeneratorℤFinGenerator {n = n} g a)))
  where
  ==-< : {n : ℕ} (a b : FinInd n)
    → fst a <ᵗ fst b → false ≡ (Fin→FinData n b == Fin→FinData n a)
  ==-< {n = (suc n)} (zero , q) (suc b , s) p = refl
  ==-< {n = suc n} (suc a , q) (suc b , s) p = ==-< (a , q) (b , s) p

  lem2 : (a y : FinInd n) (p : _)
    → Trichotomy→Bool (fst a) (fst y) p
     ≡ (Fin→FinData n y == Fin→FinData n a)
  lem2 a y (lt x) = ==-< a y x
  lem2 a y (eq x) = sym (==-diag (Fin→FinData n y))
    ∙ cong₂ _==_ refl (cong (Fin→FinData n) (sym (Fin≡ a y x)))
  lem2 a y (gt x) = ==-< y a x ∙ ==-comm _ _

  lem : (n : ℕ) (a y : FinInd n)
    → (if Trichotomy→Bool (fst y) (fst a) (fst y ≟ᵗ fst a) then 1 else 0)
     ≡ ℤFinGenerator y a
  lem n a y with (fst y ≟ᵗ fst a)
  ... | lt x = refl
  ... | eq x = refl
  ... | gt x = refl

-- Matℤ≅HomGroup sends invertible matrices to isomorphisms
Matℤ≅HomGroupInv : (n : ℕ) (M : Matℤ n n)
  → isInv M
  → isEquiv (Iso.fun (Matℤ≅HomGroup n n .fst) M .fst)
Matℤ≅HomGroupInv n M v =
  isoToIsEquiv
    (iso _ (Iso.fun (Matℤ≅HomGroup n n .fst) M⁻ .fst)
      (λ x → sym (funExt⁻ (cong fst (Matℤ≅HomGroupPresMult n n n M⁻ M)) x)
           ∙ cong (λ s → fst (Iso.fun (fst (Matℤ≅HomGroup n n)) s) x)
                  (v .snd .snd)
           ∙ funExt⁻ (cong fst (Matℤ≅HomGroupPres𝟙 n)) x)
      (λ x → sym (funExt⁻ (cong fst (Matℤ≅HomGroupPresMult n n n M M⁻)) x)
           ∙ cong (λ s → fst (Iso.fun (fst (Matℤ≅HomGroup n n)) s) x)
                  (v .snd .fst)
           ∙ funExt⁻ (cong fst (Matℤ≅HomGroupPres𝟙 n)) x))
  where
  M⁻ = v .fst
