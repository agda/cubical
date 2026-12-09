module Cubical.Algebra.OrderedAbGroup.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Sum

open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group
open import Cubical.Algebra.OrderedAbGroup.Base

open import Cubical.Relation.Binary.Order.Apartness
open import Cubical.Relation.Binary.Order.Poset
open import Cubical.Relation.Binary.Order.Pseudolattice
open import Cubical.Relation.Binary.Order.Quoset
open import Cubical.Relation.Binary.Order.QuosetReasoning

open import Cubical.Relation.Nullary

private
  variable
    ℓ ℓ' : Level

module _ (G' : OrderedAbGroup ℓ ℓ') where
  private
    G = fst G'
    G≤ = OrderedAbGroup→Pseudolattice G'
  open OrderedAbGroupStr (snd G')

  module OrderedAbGroupReasoning where
    open <-≤-Reasoning
      ( fst G')
      ( str $ OrderedAbGroup→Poset G')
      ( str $ OrderedAbGroup→Quoset G')
      ( λ x {y} {z} → <-≤-trans x y z)
      ( λ x {y} {z} → ≤-<-trans x y z)
      ( λ {x} {y} → <-≤-weaken x y)
      public

    open <-syntax public
    open ≤-syntax public
    open ≡-syntax public

    _<+[_] : {x y : G} → x < y → (z : G) → x + z < y + z
    _<+[_] x<y z = +MonoR< _ _ z x<y

    [_]+<_ : {x y : G} (z : G) → x < y → z + x < z + y
    [_]+<_ z = subst2 _<_ (+Comm _ z) (+Comm _ z) ∘ +MonoR< _ _ z

    _≤+[_] : {x y : G} → x ≤ y → (z : G) → x + z ≤ y + z
    _≤+[_] x≤y z = +MonoR≤ _ _ z x≤y

    [_]+≤_ : {x y : G} (z : G) → x ≤ y → z + x ≤ z + y
    [_]+≤_ z = subst2 _≤_ (+Comm _ z) (+Comm _ z) ∘ +MonoR≤ _ _ z

  open OrderedAbGroupReasoning

  module OrderedAbGroupTheory where
    open ApartnessStr (str (OrderedAbGroup→Apartness G')) using (_#_) public
    open AbGroupTheory (OrderedAbGroup→AbGroup G') using
      ( +-CancelL ; +-Cancel ; -AntiComm ; -Cancel- ; -Dist+ ; -Dist- ;
        minusPlus ; minusPlusMinus ; plusMinus)
    open PseudolatticeTheory G≤ public using ()
      renaming
      ( L≤∨ to L≤⊔ ; R≤∨ to R≤⊔ ; ∨Comm to ⊔Comm ; ∨Idem to ⊔Idem ;
        ∨LUB to ⊔LUB ; ∧≤L to ⊓≤L ; ∧≤R to ⊓≤R ; ∧Comm to ⊓Comm ;
        ∧Idem to ⊓Idem ; ∧GLB to ⊓GLB)
    open JoinProperties G≤ using (isJoin∨)
    open GroupTheory (AbGroup→Group (OrderedAbGroup→AbGroup G')) using
      ( invInv ; inv1g)
    open MeetProperties G≤ using (∧Mono)

    ≤→¬> : (x y : G) → x ≤ y → ¬ (y < x)
    ≤→¬> x y = equivFun (≤≃¬> x y)

    ¬<→≥ : (x y : G) → ¬ (x < y) → y ≤ x
    ¬<→≥ x y = invEq (≤≃¬> y x)

    ≥Using< : (x y : G) → (x < y → y ≤ x) → y ≤ x
    ≥Using< x y <→≥ = ¬<→≥ x y (∘diag (≤→¬> y x ∘ <→≥))

    +MonoL< : (x y z : G) → x < y → z + x < z + y
    +MonoL< x y z = subst2 _<_ (+Comm _ _) (+Comm _ _) ∘ +MonoR< x y z

    +Mono< : (x y z w : G) → x < y → z < w → x + z < y + w
    +Mono< x y z w x<y z<w = is-trans< _ _ _ (+MonoR< _ _ _ x<y) (+MonoL< _ _ _ z<w)

    +MonoL≤ : (x y z : G) → x ≤ y → z + x ≤ z + y
    +MonoL≤ x y z = subst2 _≤_ (+Comm _ _) (+Comm _ _) ∘ +MonoR≤ x y z

    +Mono≤ : (x y z w : G) → x ≤ y → z ≤ w → x + z ≤ y + w
    +Mono≤ x y z w x≤y z≤w = is-trans≤ _ _ _ (+MonoR≤ _ _ _ x≤y) (+MonoL≤ _ _ _ z≤w)

    <SumLeftPos : (x y : G) → 0g < y → x < x + y
    <SumLeftPos x y = subst (_< x + y) (+IdR x) ∘ +MonoL< 0g y x

    <SumRightPos : (x y : G) → 0g < y → x < y + x
    <SumRightPos x y = subst (_< y + x) (+IdL x) ∘ +MonoR< 0g y x

    ≤SumLeftNonNeg : (x y : G) → 0g ≤ y → x ≤ x + y
    ≤SumLeftNonNeg x y = subst (_≤ x + y) (+IdR x) ∘ +MonoL≤ 0g y x

    ≤SumRightNonNeg : (x y : G) → 0g ≤ y → x ≤ y + x
    ≤SumRightNonNeg x y = subst (_≤ y + x) (+IdL x) ∘ +MonoR≤ 0g y x

    0<+Closed : (x y : G) → 0g < x → 0g < y → 0g < x + y
    0<+Closed x y = (subst (_< x + y) (+IdL 0g) ∘_) ∘ +Mono< _ _ _ _

    0≤+Closed : (x y : G) → 0g ≤ x → 0g ≤ y → 0g ≤ x + y
    0≤+Closed x y = (subst (_≤ x + y) (+IdL 0g) ∘_) ∘ +Mono≤ _ _ _ _

    isTight# : (x y : G) → ¬ x # y → x ≡ y
    isTight# x y ¬x#y = is-antisym x y (¬<→≥ y x (¬x#y ∘ inr)) (¬<→≥ x y (¬x#y ∘ inl))

    ≡→¬# : (x y : G) → x ≡ y → ¬ (x # y)
    ≡→¬# x y = flip $ isApartness→ImpliesInequality isApartness x y
      where open ApartnessStr (str (OrderedAbGroup→Apartness G'))

    isSeparated : Separated G
    isSeparated x y = isTight# x y ∘ Stable¬ ∘ _∘ _∘ (≡→¬# x y)

    +PseudolatticeEquivR : (z : G) → PseudolatticeEquiv G≤ G≤
    fst (fst (+PseudolatticeEquivR z)) = _+ z
    snd (fst (+PseudolatticeEquivR z)) =
      isoToIsEquiv
        ( iso (_+ z) (_- z)
          ( λ x → minusPlus x z)
          ( λ x → plusMinus x z))
    snd (+PseudolatticeEquivR z) =
      makeIsPseudolatticeEquiv
        ( fst $ +PseudolatticeEquivR z)
        ( λ x y → +MonoR≤ x y z)
        ( λ x y → +MonoR≤ x y (- z))

    +DistL⊓ : (x y z : G) → (x ⊓ y) + z ≡ (x + z) ⊓ (y + z)
    +DistL⊓ x y z = pres∧ (+PseudolatticeEquivR z) x y

    +DistL⊔ : (x y z : G) → (x ⊔ y) + z ≡ (x + z) ⊔ (y + z)
    +DistL⊔ x y z = pres∨ (+PseudolatticeEquivR z) x y

    +CancelR≤ : (x y z : G) → x + z ≤ y + z → x ≤ y
    +CancelR≤ x y z x+z≤y+z =
      subst2 _≤_ (plusMinus x z) (plusMinus y z)
        ( +MonoR≤ (x + z) (y + z) (- z) x+z≤y+z)

    +CancelR< : (x y z : G) → x + z < y + z → x < y
    +CancelR< x y z x+z<y+z =
      subst2 _<_ (plusMinus x z) (plusMinus y z)
        ( +MonoR< (x + z) (y + z) (- z) x+z<y+z)

    -Flip≤ : (x y : G) → x ≤ y → - y ≤ - x
    -Flip≤ x y x≤y = begin≤
      - y
        ≡→≤⟨ sym $ +-CancelL x (- y) ⟩
      x + (- x - y)
        ≤⟨ x≤y ≤+[ - x - y ] ⟩
      y + (- x - y)
        ≡→≤⟨ +-Cancel y (- x) ⟩
      - x ◾

    -Flip< : (x y : G) → x < y → - y < - x
    -Flip< x y x<y = begin<
      - y
        ≡→≤⟨ sym $ +-CancelL x (- y) ⟩
      x + (- x - y)
        <⟨ x<y <+[ - x - y ] ⟩
      y + (- x - y)
        ≡→≤⟨ +-Cancel y (- x) ⟩
      - x ◾

    0<→-<0 : (x : G) → 0g < x → - x < 0g
    0<→-<0 x = subst (- x <_) inv1g ∘ -Flip< 0g x

    <0→0<- : (x : G) → x < 0g → 0g < - x
    <0→0<- x = subst (_< - x) inv1g ∘ -Flip< x 0g

    0≤→-≤0 : (x : G) → 0g ≤ x → - x ≤ 0g
    0≤→-≤0 x = subst (- x ≤_) inv1g ∘ -Flip≤ 0g x

    ≤0→0≤- : (x : G) → x ≤ 0g → 0g ≤ - x
    ≤0→0≤- x = subst (_≤ - x) inv1g ∘ -Flip≤ x 0g

    ≤→0≤Δ : (x y : G) → x ≤ y → 0g ≤ y - x
    ≤→0≤Δ x y x≤y = begin≤
      0g
        ≡→≤⟨ sym $ +InvR x ⟩
      x - x
        ≤⟨ x≤y ≤+[ - x ] ⟩
      y - x ◾

    0≤Δ→≤ : (x y : G) → 0g ≤ y - x → x ≤ y
    0≤Δ→≤ x y 0≤y-x = begin≤
      x
        ≡→≤⟨ sym $ +IdL x ⟩
      0g + x
        ≤⟨ 0≤y-x ≤+[ x ] ⟩
      (y - x) + x
        ≡→≤⟨ minusPlus y x ⟩
      y ◾

    <→0<Δ : (x y : G) → x < y → 0g < y - x
    <→0<Δ x y x<y = begin<
      0g
        ≡→≤⟨ sym $ +InvR x ⟩
      x - x
        <⟨ x<y <+[ - x ] ⟩
      y - x ◾

    0<Δ→< : (x y : G) → 0g < y - x → x < y
    0<Δ→< x y 0<y-x = begin<
      x
        ≡→≤⟨ sym $ +IdL x ⟩
      0g + x
        <⟨ 0<y-x <+[ x ] ⟩
      (y - x) + x
        ≡→≤⟨ minusPlus y x ⟩
      y ◾

    -PseudolatticeEquiv : PseudolatticeEquiv G≤ (DualPseudolattice G≤)
    fst (fst -PseudolatticeEquiv) = -_
    snd (fst -PseudolatticeEquiv) = isoToIsEquiv (iso -_ -_ invInv invInv)
    snd -PseudolatticeEquiv =
      makeIsPseudolatticeEquiv
        ( fst -PseudolatticeEquiv)
        ( -Flip≤)
        ( flip -Flip≤)

    -⊓ : (x y : G) → - (x ⊓ y) ≡ (- x) ⊔ (- y)
    -⊓ x y = pres∧ -PseudolatticeEquiv x y

    -⊔ : (x y : G) → - (x ⊔ y) ≡ (- x) ⊓ (- y)
    -⊔ x y = pres∨ -PseudolatticeEquiv x y

    abs : G → G
    abs z = z ⊔ (- z)

    ≤abs : (z : G) → z ≤ abs z
    ≤abs z = L≤⊔

    -≤abs : (z : G) → - z ≤ abs z
    -≤abs z = R≤⊔

    0≤abs : (z : G) → 0g ≤ abs z
    0≤abs z =
      invEq
        ( ≤≃¬> 0g $ abs z)
        ( λ ∣z∣<0 →
          is-irrefl 0g
            ( begin<
              0g
                ≡→≤⟨ sym inv1g ⟩
              - 0g
                <⟨ -Flip< (abs z) 0g ∣z∣<0 ⟩
              - abs z
                ≤⟨ -Flip≤ z (abs z) (≤abs z) ⟩
              - z
                ≤⟨ -≤abs z ⟩
              abs z
                <⟨ ∣z∣<0 ⟩
              0g ◾))

    abs- : (x : G) → abs (- x) ≡ abs x
    abs- x = cong ((- x) ⊔_) (invInv x) ∙ ⊔Comm

    abs-Comm : (x y : G) → abs (x - y) ≡ abs (y - x)
    abs-Comm x y =
      (x - y) ⊔ (- (x - y))
        ≡⟨ ⊔Comm ⟩
      (- (x - y)) ⊔ (x - y)
        ≡⟨ cong₂ _⊔_ (-AntiComm x y) (sym $ -AntiComm y x) ⟩
      (y - x) ⊔ (- (y - x)) ∎

    absΔ<→<+ : (x y z : G) → abs (x - y) < z → y < x + z
    absΔ<→<+ x y z ∣x-y∣<z = begin<
      y
        ≡→≤⟨ sym $ -Cancel- x y ⟩
      x + (- (x - y))
        ≤⟨ [ x ]+≤ -≤abs (x - y) ⟩
      x + abs (x - y)
        <⟨ [ x ]+< ∣x-y∣<z ⟩
      x + z ◾

    absΔ⊓≤R : (x y z : G) → abs ((x ⊓ z) - (y ⊓ z)) ≤ abs (x - y)
    absΔ⊓≤R x y z =
      ⊔LUB (Δ⊓≤ x y)
        ( subst2 _≤_ (sym $ -AntiComm (x ⊓ z) (y ⊓ z)) (abs-Comm y x)
          ( Δ⊓≤ y x))
      where
      Δ⊓≤ : (a b : G) → (a ⊓ z) - (b ⊓ z) ≤ abs (a - b)
      Δ⊓≤ a b = begin≤
        (a ⊓ z) - (b ⊓ z)
          ≡→≤⟨ sym $ minusPlusMinus (a ⊓ z) d (b ⊓ z) ⟩
        ((a ⊓ z) - d) + (d - (b ⊓ z))
          ≤⟨ meetSubtractBound≤ ≤+[ d - (b ⊓ z) ] ⟩
        (b ⊓ z) + (d - (b ⊓ z))
          ≡→≤⟨ +-Cancel (b ⊓ z) d ⟩
        d ◾
        where
        d : G
        d = abs $ a - b

        subtractBound≤ : a - d ≤ b
        subtractBound≤ = begin≤
          a - d
            ≡→≤⟨ sym $ minusPlusMinus a b d ⟩
          (a - b) + (b - d)
            ≤⟨ ≤abs (a - b) ≤+[ b - d ] ⟩
          d + (b - d)
            ≡→≤⟨ +-Cancel d b ⟩
          b ◾

        subtractNonnegative≤ : z - d ≤ z
        subtractNonnegative≤ = begin≤
          z - d
            ≤⟨ [ z ]+≤ -Flip≤ 0g (abs $ a - b) (0≤abs $ a - b) ⟩
          z + (- 0g)
            ≡→≤⟨ cong (z +_) inv1g ∙ +IdR z ⟩
          z ◾

        meetSubtractBound≤ : (a ⊓ z) - d ≤ b ⊓ z
        meetSubtractBound≤ = begin≤
          (a ⊓ z) - d
            ≡→≤⟨ +DistL⊓ a z (- d) ⟩
          (a - d) ⊓ (z - d)
            ≤⟨ ∧Mono subtractBound≤ subtractNonnegative≤ ⟩
          b ⊓ z ◾

    absΔ⊓≤L : (x y z : G) → abs ((x ⊓ y) - (x ⊓ z)) ≤ abs (y - z)
    absΔ⊓≤L x y z =
      subst
        ( λ w → abs w ≤ abs (y - z))
        ( cong₂ _-_ ⊓Comm ⊓Comm)
        ( absΔ⊓≤R y z x)

    absΔ⊔≤R : (x y z : G) → abs ((x ⊔ z) - (y ⊔ z)) ≤ abs (x - y)
    absΔ⊔≤R x y z =
      subst2 _≤_ meetsToJoins (absΔ- x y) (absΔ⊓≤R (- x) (- y) (- z))
      where
      absΔ- : (a b : G) → abs ((- a) - (- b)) ≡ abs (a - b)
      absΔ- a b = cong abs (sym $ -Dist- a b) ∙ abs- (a - b)

      meetsToJoins :
        abs (((- x) ⊓ (- z)) - ((- y) ⊓ (- z))) ≡ abs ((x ⊔ z) - (y ⊔ z))
      meetsToJoins =
        abs (((- x) ⊓ (- z)) - ((- y) ⊓ (- z)))
          ≡⟨ cong abs $ cong₂ _-_ (sym $ -⊔ x z) (sym $ -⊔ y z) ⟩
        abs ((- (x ⊔ z)) - (- (y ⊔ z)))
          ≡⟨ absΔ- (x ⊔ z) (y ⊔ z) ⟩
        abs ((x ⊔ z) - (y ⊔ z)) ∎

    absΔ⊔≤L : (x y z : G) → abs ((x ⊔ y) - (x ⊔ z)) ≤ abs (y - z)
    absΔ⊔≤L x y z =
      subst
        ( λ w → abs w ≤ abs (y - z))
        ( cong₂ _-_ ⊔Comm ⊔Comm)
        ( absΔ⊔≤R y z x)

    0≤→abs≡id : (x : G) → 0g ≤ x → abs x ≡ x
    0≤→abs≡id x 0≤x =
      is-antisym (abs x) x
        ( ⊔LUB
          ( is-refl x)
          ( is-trans≤ (- x) 0g x (0≤→-≤0 x 0≤x) 0≤x))
        ( ≤abs x)

    absAbs : (x : G) → abs (abs x) ≡ abs x
    absAbs x = 0≤→abs≡id (abs x) $ 0≤abs x

    abs0 : abs 0g ≡ 0g
    abs0 = 0≤→abs≡id 0g (is-refl 0g)

    abs≤0→≡0 : (z : G) → abs z ≤ 0g → z ≡ 0g
    abs≤0→≡0 z ∣z∣≤0 = is-antisym z 0g
      ( begin≤
        z
          ≤⟨ ≤abs z ⟩
        abs z
          ≤⟨ ∣z∣≤0 ⟩
        0g ◾)
      ( begin≤
        0g
          ≡→≤⟨ sym inv1g ⟩
        - 0g
          ≤⟨ -Flip≤ (abs z) 0g ∣z∣≤0 ⟩
        - abs z
          ≤⟨ -Flip≤ (- z) (abs z) (-≤abs z) ⟩
        - - z
          ≡→≤⟨ invInv z ⟩
        z ◾)

    #→0<abs : (z : G) → z # 0g → 0g < abs z
    #→0<abs z (inl z<0) = begin<
      0g
        ≡→≤⟨ sym inv1g ⟩
      - 0g
        <⟨ -Flip< z 0g z<0 ⟩
      - z
        ≤⟨ -≤abs z ⟩
      abs z ◾
    #→0<abs z (inr 0<z) = begin<
      0g
        <⟨ 0<z ⟩
      z
        ≤⟨ ≤abs z ⟩
      abs z ◾

    ≤0→abs≡- : (x : G) → x ≤ 0g → abs x ≡ - x
    ≤0→abs≡- x x≤0 = sym (abs- x) ∙ 0≤→abs≡id (- x) (≤0→0≤- x x≤0)

    0<→abs≡id : (x : G) → 0g < x → abs x ≡ x
    0<→abs≡id x = 0≤→abs≡id x ∘ <-≤-weaken 0g x

    <0→abs≡- : (x : G) → x < 0g → abs x ≡ - x
    <0→abs≡- x = ≤0→abs≡- x ∘ <-≤-weaken x 0g

    ▵≤ : (x y : G) → abs (x + y) ≤ abs x + abs y
    ▵≤ x y =
      ⊔LUB
        ( begin≤
          x + y
            ≤⟨ ≤abs x ≤+[ y ] ⟩
          abs x + y
            ≤⟨ [ abs x ]+≤ ≤abs y ⟩
          abs x + abs y ◾)
        ( begin≤
          - (x + y)
            ≡→≤⟨ -Dist+ x y ⟩
          - x - y
            ≤⟨ -≤abs x ≤+[ - y ] ⟩
          abs x - y
            ≤⟨ [ abs x ]+≤ -≤abs y ⟩
          abs x + abs y ◾)

    triangularInequality- ▵≤- : (x y z : G) → abs (x - y) ≤ abs (x - z) + abs (z - y)
    triangularInequality- x y z = begin≤
      abs (x - y)
        ≡→≤⟨ cong abs (sym $ minusPlusMinus x z y) ⟩
      abs ((x - z) + (z - y))
        ≤⟨ ▵≤ (x - z) (z - y) ⟩
      abs (x - z) + abs (z - y) ◾

    ▵≤- = triangularInequality-

    abs≤≃ : (x y : G) → (abs x ≤ y) ≃ (x ≤ y) × (- x ≤ y)
    abs≤≃ x y = isJoin∨

    absΔabs≤ : (x y : G) → abs (abs x - abs y) ≤ abs (x - y)
    absΔabs≤ x y =
      invEq
        ( abs≤≃ (abs x - abs y) (abs $ x - y))
        ( bound x y ,
          subst2 _≤_ (sym $ -AntiComm (abs x) (abs y)) (abs-Comm y x)
            ( bound y x))
      where
      bound : (a b : G) → abs a - abs b ≤ abs (a - b)
      bound a b = begin≤
        abs a - abs b
          ≤⟨ absBelowSum ≤+[ - abs b ] ⟩
        (abs (a - b) + abs b) - abs b
          ≡→≤⟨ plusMinus (abs $ a - b) (abs b) ⟩
        abs (a - b) ◾
        where
        absBelowSum : abs a ≤ abs (a - b) + abs b
        absBelowSum = begin≤
          abs a
            ≡→≤⟨ cong abs $ sym $ minusPlus a b ⟩
          abs ((a - b) + b)
            ≤⟨ ▵≤ (a - b) b ⟩
          abs (a - b) + abs b ◾

    abs<→< : (x y : G) → abs x < y → x < y
    abs<→< x y ∣x∣<y = ≤-<-trans x (abs x) y (≤abs x) ∣x∣<y

    abs<→-< : (x y : G) → abs x < y → - y < x
    abs<→-< x y ∣x∣<y =
      subst
        ( - y <_)
        ( invInv x)
        ( -Flip< (- x) y $ ≤-<-trans (- x) (abs x) y (-≤abs x) ∣x∣<y)
