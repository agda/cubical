{-# OPTIONS --safe --lossy-unification #-}
module Cubical.Algebra.AbGroup.FinitePresentation.Instances where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.FinitePresentation
open import Cubical.Algebra.AbGroup.FinitePresentation.Classification
open import Cubical.Algebra.AbGroup.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.AbGroup.Instances.Int
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group
open import Cubical.Data.Nat renaming (isEven to isEvenℕ ; _+_ to _+ℕ_)
open import Cubical.Data.Nat.IsEven
open import Cubical.Data.Bool hiding (_≤_)
open import Cubical.Data.Unit
open import Cubical.Data.Int as ℤData renaming (_+_ to _+ℤ_)
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Algebra.Group.QuotientGroup
open import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.AbGroup.Instances.FreeAbGroup
open import Cubical.Algebra.Group.Instances.Unit
open import Cubical.Algebra.Group.Instances.Bool
open import Cubical.HITs.Truncation as TR
open import Cubical.Data.Empty as ⊥
open import Cubical.Algebra.Group.ZAction
open import Cubical.Algebra.AbGroup.Instances.Unit

private
  variable
    ℓ : Level

open FinitePresentation
open AbGroupStr

finPresTrivialAbGroup : FinitePresentation {ℓ = ℓ} UnitAbGroup
finPresTrivialAbGroup .nGens = 0
finPresTrivialAbGroup .nRels = 0
finPresTrivialAbGroup .rels = (λ x y → pos 0) , record { pres· = λ x y i x₁ → pos 0 ; pres1 = λ i x → pos 0 ; presinv = λ x i x₁ → pos 0 }
finPresTrivialAbGroup .fpiso .fst .Iso.fun = λ x → [ (λ x₁ → pos 0) ]
finPresTrivialAbGroup .fpiso .fst .Iso.inv = λ x → lift tt
finPresTrivialAbGroup .fpiso .fst .Iso.sec = elimProp (λ x → is-set (snd (ℤ[Fin 0 ] /Im _) ) _ _) λ a → cong [_] (funExt (λ { () }))
finPresTrivialAbGroup .fpiso .fst .Iso.ret (lift tt) = refl
finPresTrivialAbGroup .fpiso .snd = record { pres· = λ x y i →  [ (λ x₁ → pos 0) ] ; pres1 = λ i → [ (λ x → pos 0) ] ; presinv = λ x i → [ (λ x₁ → pos 0) ] }

isFPTrivialAbGroup : isFinitelyPresented {ℓ = ℓ} UnitAbGroup
isFPTrivialAbGroup = ∣ finPresTrivialAbGroup ∣₁

finPresℤ : FinitePresentation {ℓ = ℓ-zero} ℤAbGroup
finPresℤ .nGens = 1
finPresℤ .nRels = 0
finPresℤ .rels = (λ x y → 0) , record { pres· = λ x y i x₁ → 0 ; pres1 = λ i x → 0 ; presinv = λ x i x₁ → 0 }
finPresℤ .fpiso .fst .Iso.fun = λ x → [ (λ x₁ → x) ]
finPresℤ .fpiso .fst .Iso.inv = SQ.rec isSetℤ (λ x → x (0 , tt)) λ a b
  → PT.elim (λ _ → isSetℤ _ _)
     (λ {(_ , p) → (cong (a (0 , tt) +ℤ_) (sym (+InvL (snd ℤAbGroup) (b (0 , tt))))
                  ∙ ℤData.+Assoc (a (0 , tt)) (ℤData.- b (0 , tt)) (b (0 , tt)))
                  ∙ sym (cong (_+ℤ b (0 , tt)) (funExt⁻ p (0 , tt)))
                  ∙ ℤData.+Comm 0 (b (0 , tt))})
finPresℤ .fpiso .fst .Iso.sec = SQ.elimProp (λ _ → squash/ _ _)
  λ a → cong [_] (funExt λ { (zero , tt) i → a (0 , tt)})
finPresℤ .fpiso .fst .Iso.ret _ = refl
finPresℤ .fpiso .snd = makeIsGroupHom λ _ _ → refl

isFPℤ : isFinitelyPresented {ℓ = ℓ-zero} ℤAbGroup
isFPℤ = ∣ finPresℤ ∣₁

BoolAbGroupStr : AbGroupStr Bool
BoolAbGroupStr = Group→AbGroup BoolGroup (λ { false false → refl ; false true → refl ; true false → refl ; true true → refl }) .snd

_·𝐁_ : Bool → Bool → Bool
_·𝐁_ =  GroupStr._·_ (snd BoolGroup)

BoolGroupComm : (x y : Bool) → (x ·𝐁 y) ≡ (y ·𝐁 x)
BoolGroupComm false false = refl
BoolGroupComm false true = refl
BoolGroupComm true false = refl
BoolGroupComm true true = refl

BoolPresHom : AbGroupHom ℤ[Fin 1 ] ℤ[Fin 1 ]
BoolPresHom .fst a s = a s +ℤ a s
BoolPresHom .snd = makeIsGroupHom λ f g
  → funExt λ {(zero , tt)
  → AbGroupTheory.comm-4 ℤAbGroup (f (zero , tt)) (g (zero , tt)) (f (zero , tt)) (g (zero , tt))}

doubleHomℤ : GroupHom ℤGroup ℤGroup
doubleHomℤ .fst a = a +ℤ a
doubleHomℤ .snd = makeIsGroupHom λ a b → AbGroupTheory.comm-4 ℤAbGroup a b a b

ℤ[Fin1]≅ℤ : GroupIso ℤGroup (AbGroup→Group ℤ[Fin 1 ])
ℤ[Fin1]≅ℤ .fst .Iso.fun f _ = f
ℤ[Fin1]≅ℤ .fst .Iso.inv f = f (0 , tt)
ℤ[Fin1]≅ℤ .fst .Iso.sec f = funExt λ {(0 , tt) → refl}
ℤ[Fin1]≅ℤ .fst .Iso.ret f = refl
ℤ[Fin1]≅ℤ .snd = makeIsGroupHom λ _ _ → refl

finPresBoolAbGroup' : FinitePresentation {ℓ = ℓ-zero}
  (Group→AbGroup BoolGroup BoolGroupComm)
finPresBoolAbGroup' .nGens = 1
finPresBoolAbGroup' .nRels = 1
finPresBoolAbGroup' .rels = BoolPresHom
finPresBoolAbGroup' .fpiso =
  compGroupIso
    (compGroupIso (invGroupIso ℤGroup/2≅Bool)
      (invGroupIso (ℤ/imIso doubleHomℤ)))
        (Hom/ImIso _ _ ℤ[Fin1]≅ℤ ℤ[Fin1]≅ℤ λ _ → refl)


isFPBool : isFinitelyPresented (Group→AbGroup BoolGroup BoolGroupComm)
isFPBool = ∣ finPresBoolAbGroup' ∣₁
