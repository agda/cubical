{-# OPTIONS --lossy-unification #-}
module Cubical.Algebra.DistLattice.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Foundations.SIP

open import Cubical.Data.Sigma

open import Cubical.Structures.Axioms
open import Cubical.Structures.Auto
open import Cubical.Structures.Macro
open import Cubical.Algebra.Semigroup
open import Cubical.Algebra.Monoid
open import Cubical.Algebra.CommMonoid
open import Cubical.Algebra.Semilattice
open import Cubical.Algebra.Lattice
open import Cubical.Algebra.DistLattice.Base

open import Cubical.Relation.Binary.Order.Poset

private
  variable
    ℓ ℓ' ℓ'' : Level

module _ where
  open LatticeHoms

  compDistLatticeHom : (L : DistLattice ℓ) (M : DistLattice ℓ') (N : DistLattice ℓ'')
                  → DistLatticeHom L M → DistLatticeHom M N → DistLatticeHom L N
  compDistLatticeHom L M N = compLatticeHom {L = DistLattice→Lattice L} {DistLattice→Lattice M} {DistLattice→Lattice N}

  _∘dl_ : {L : DistLattice ℓ} {M : DistLattice ℓ'} {N : DistLattice ℓ''}
        → DistLatticeHom M N → DistLatticeHom L M → DistLatticeHom L N
  g ∘dl f = compDistLatticeHom _ _ _ f g

  compIdDistLatticeHom : {L M : DistLattice ℓ} (f : DistLatticeHom L M)
                    → compDistLatticeHom _ _ _ (idDistLatticeHom L) f ≡ f
  compIdDistLatticeHom = compIdLatticeHom

  idCompDistLatticeHom : {L M : DistLattice ℓ} (f : DistLatticeHom L M)
                    → compDistLatticeHom _ _ _ f (idDistLatticeHom M) ≡ f
  idCompDistLatticeHom = idCompLatticeHom

  compAssocDistLatticeHom : {L M N U : DistLattice ℓ}
                         (f : DistLatticeHom L M) (g : DistLatticeHom M N) (h : DistLatticeHom N U)
                       → compDistLatticeHom _ _ _ (compDistLatticeHom _ _ _ f g) h
                       ≡ compDistLatticeHom _ _ _ f (compDistLatticeHom _ _ _ g h)
  compAssocDistLatticeHom = compAssocLatticeHom

module DistLatticeTheory (L' : DistLattice ℓ) where
  private L = fst L'
  open DistLatticeStr (snd L')

  -- Birkhoff's cancellation law in distributive lattices:
  -- if x ∧ y ≡ x ∧ z and x ∨ y ≡ x ∨ z, then y ≡ z.
  distLatticeCancel : ∀ x y z → x ∧l y ≡ x ∧l z → x ∨l y ≡ x ∨l z → y ≡ z
  distLatticeCancel x y z p∧ p∨ =
    y
      ≡⟨ sym (∧lAbsorb∨l y x) ⟩
    y ∧l (y ∨l x)
      ≡⟨ cong (y ∧l_) (∨lComm y x ∙ p∨) ⟩
    y ∧l (x ∨l z)
      ≡⟨ ∧lLdist∨l y x z ⟩
    (y ∧l x) ∨l (y ∧l z)
      ≡⟨ cong (_∨l (y ∧l z)) (∧lComm y x ∙ p∧) ⟩
    (x ∧l z) ∨l (y ∧l z)
      ≡⟨ sym (∧lRdist∨l z x y) ⟩
    (x ∨l y) ∧l z
      ≡⟨ cong (_∧l z) p∨ ⟩
    (x ∨l z) ∧l z
      ≡⟨ ∧lComm (x ∨l z) z ∙ cong (z ∧l_) (∨lComm x z) ∙ ∧lAbsorb∨l z x ⟩
    z ∎

  -- Ternary median operation in a distributive lattice and its dual form.
  median : L → L → L → L
  median x y z = (x ∧l y) ∨l ((y ∧l z) ∨l (z ∧l x))

  medianDual : L → L → L → L
  medianDual x y z = (x ∨l y) ∧l ((y ∨l z) ∧l (z ∨l x))

  -- Birkhoff's self-dual median theorem:
  -- (x ∧ y) ∨ ((y ∧ z) ∨ (z ∧ x)) ≡ (x ∨ y) ∧ ((y ∨ z) ∧ (z ∨ x)).
  median-self-dual : ∀ x y z → median x y z ≡ medianDual x y z
  median-self-dual x y z =
    (x ∧l y) ∨l ((y ∧l z) ∨l (z ∧l x))
      ≡⟨ cong ((x ∧l y) ∨l_)
          (∨lComm (y ∧l z) (z ∧l x)
           ∙ cong ((z ∧l x) ∨l_) (∧lComm y z)
           ∙ sym (∧lLdist∨l z x y)) ⟩
    (x ∧l y) ∨l (z ∧l (x ∨l y))
      ≡⟨ ∨lLdist∧l (x ∧l y) z (x ∨l y) ⟩
    ((x ∧l y) ∨l z) ∧l ((x ∧l y) ∨l (x ∨l y))
      ≡⟨ cong (((x ∧l y) ∨l z) ∧l_)
          (∨lComm (x ∧l y) (x ∨l y)
           ∙ sym (∨lAssoc x y (x ∧l y))
           ∙ cong (x ∨l_) (cong (y ∨l_) (∧lComm x y) ∙ ∨lAbsorb∧l y x)) ⟩
    ((x ∧l y) ∨l z) ∧l (x ∨l y)
      ≡⟨ ∧lComm ((x ∧l y) ∨l z) (x ∨l y) ⟩
    (x ∨l y) ∧l ((x ∧l y) ∨l z)
      ≡⟨ cong ((x ∨l y) ∧l_)
          (∨lRdist∧l z x y
           ∙ cong ((x ∨l z) ∧l_) (∨lComm y z)
           ∙ ∧lComm (x ∨l z) (z ∨l y)
           ∙ cong (_∧l (x ∨l z)) (∨lComm z y)
           ∙ cong ((y ∨l z) ∧l_) (∨lComm x z)) ⟩
    (x ∨l y) ∧l ((y ∨l z) ∧l (z ∨l x)) ∎

  median-idem-l : ∀ x y → median x x y ≡ x
  median-idem-l x y =
    (x ∧l x) ∨l ((x ∧l y) ∨l (y ∧l x))
      ≡⟨ cong₂ _∨l_ (∧lIdem x)
          (cong ((x ∧l y) ∨l_) (∧lComm y x) ∙ ∨lIdem (x ∧l y)) ⟩
    x ∨l (x ∧l y)
      ≡⟨ ∨lAbsorb∧l x y ⟩
    x ∎

  median-comm12 : ∀ x y z → median x y z ≡ median y x z
  median-comm12 x y z =
    (x ∧l y) ∨l ((y ∧l z) ∨l (z ∧l x))
      ≡⟨ cong₂ _∨l_ (∧lComm x y)
          (∨lComm (y ∧l z) (z ∧l x) ∙ cong₂ _∨l_ (∧lComm z x) (∧lComm y z)) ⟩
    (y ∧l x) ∨l ((x ∧l z) ∨l (z ∧l y)) ∎

  median-comm23 : ∀ x y z → median x y z ≡ median x z y
  median-comm23 x y z =
    (x ∧l y) ∨l ((y ∧l z) ∨l (z ∧l x))
      ≡⟨ ∨lAssoc (x ∧l y) (y ∧l z) (z ∧l x) ⟩
    ((x ∧l y) ∨l (y ∧l z)) ∨l (z ∧l x)
      ≡⟨ ∨lComm ((x ∧l y) ∨l (y ∧l z)) (z ∧l x) ⟩
    (z ∧l x) ∨l ((x ∧l y) ∨l (y ∧l z))
      ≡⟨ cong₂ _∨l_ (∧lComm z x)
          (∨lComm (x ∧l y) (y ∧l z) ∙ cong₂ _∨l_ (∧lComm y z) (∧lComm x y)) ⟩
    (x ∧l z) ∨l ((z ∧l y) ∨l (y ∧l x)) ∎

  median-idem-r : ∀ x y → median x y y ≡ y
  median-idem-r x y =
    median-comm12 x y y ∙ median-comm23 y x y ∙ median-idem-l y x
