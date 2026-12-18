module Cubical.Algebra.AbGroup.Instances.Unit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Unit renaming (Unit* to UnitType)

open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group.Instances.Unit using (UnitGroup)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom ; GroupIso→GroupEquiv)

private
  variable
    ℓ ℓ' : Level

open AbGroupStr
open IsAbGroup

UnitAbGroup : AbGroup ℓ
fst UnitAbGroup = UnitType
0g (snd UnitAbGroup) = tt*
_+_ (snd UnitAbGroup) = λ _ _ → tt*
- snd UnitAbGroup = λ _ → tt*
isGroup (isAbGroup (snd UnitAbGroup)) = GroupStr.isGroup (snd UnitGroup)
+Comm (isAbGroup (snd UnitAbGroup)) = λ _ _ → refl

UnitAbGroupEquiv : (G : AbGroup ℓ)
  → GroupEquiv {ℓ} {ℓ} (AbGroup→Group G) UnitGroup
  → AbGroupEquiv {ℓ} {ℓ} G UnitAbGroup
UnitAbGroupEquiv G (e , isHom-e) = e , isHom-e

-- An abelian group with contractible carrier is trivial
contrAbGroupEquivUnit : {G : AbGroup ℓ} → isContr ⟨ G ⟩
  → AbGroupEquiv G (UnitAbGroup {ℓ = ℓ'})
contrAbGroupEquivUnit c = GroupIso→GroupEquiv (e , makeIsGroupHom λ _ _ → refl)
  where
  e : Iso _ _
  Iso.fun e _ = tt*
  Iso.inv e _ = fst c
  Iso.sec e _ = refl
  Iso.ret e = snd c

-- Any contractible type is an abelian group
contrAbGroupStr : {A : Type ℓ} → isContr A → AbGroupStr A
0g (contrAbGroupStr c) = fst c
_+_ (contrAbGroupStr c) _ _ = fst c
- contrAbGroupStr c = λ _ → fst c
isAbGroup (contrAbGroupStr c) =
  makeIsAbGroup (isProp→isSet (isContr→isProp c))
                (λ _ _ _ → refl)
                (λ _ → isContr→isProp c _ _)
                (λ _ → refl)
                (λ _ _ → refl)
