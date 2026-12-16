{-

The delooping of the automorphism group of a type: BAut(Y)

Following Definition 4.5 of

  Michael Shulman, "Idempotents in intensional type theory",
  LMCS 12(3:9), 2016 (arXiv:1507.03634)

BAut Y is the connected component of the universe at Y, i.e. the type of
types that are merely equal to Y. It is pointed by Y itself.

Contents:

  * paths in BAut Y are paths (equivalently, by univalence, equivalences)
    of the underlying types, because being merely equal to Y is a proposition
  * the loop space of BAut Y at its base point is the type of automorphisms
    of Y, and the equivalence takes composition of automorphisms to
    concatenation of loops
  * BAut Y is equivalent to TypeEqvTo ℓ Y from Cubical.Structures.TypeEqvTo,
    the type of types that are merely equivalent to Y, by univalence
  * BAut Y is connected

-}
module Cubical.Homotopy.BAut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence

open import Cubical.Data.Sigma

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace

open import Cubical.Structures.TypeEqvTo

private
  variable
    ℓ : Level

-- The connected component of the universe at Y
BAut : Type ℓ → Type (ℓ-suc ℓ)
BAut {ℓ = ℓ} Y = Σ[ Z ∈ Type ℓ ] ∥ Z ≡ Y ∥₁

-- The base point (Y , ∣ refl ∣₁)
baseBAut : {Y : Type ℓ} → BAut Y
baseBAut {Y = Y} = Y , ∣ refl ∣₁

BAut∙ : (Y : Type ℓ) → Pointed (ℓ-suc ℓ)
BAut∙ Y = BAut Y , baseBAut

module _ {Y : Type ℓ} where

  ----------------------------------------------------------------------------
  -- Paths in BAut Y

  -- A path between the underlying types gives a path in BAut Y,
  -- since being merely equal to Y is a proposition
  BAutPath : {Z Z' : BAut Y} → fst Z ≡ fst Z' → Z ≡ Z'
  BAutPath {Z} {Z'} p i =
    p i , isProp→PathP (λ i → squash₁ {A = p i ≡ Y}) (snd Z) (snd Z') i

  BAutPath≃TypePath : {Z Z' : BAut Y} → (Z ≡ Z') ≃ (fst Z ≡ fst Z')
  BAutPath≃TypePath = invEquiv (Σ≡PropEquiv (λ _ → squash₁))

  -- BAutPath preserves concatenation
  BAutPathComp : (Z Z' Z'' : BAut Y) (p : fst Z ≡ fst Z') (q : fst Z' ≡ fst Z'')
    → BAutPath {Z = Z} {Z' = Z''} (p ∙ q)
    ≡ BAutPath {Z = Z} {Z' = Z'} p ∙ BAutPath {Z = Z'} {Z' = Z''} q
  BAutPathComp Z Z' Z'' p q =
    sym (retEq e _) ∙ cong (invEq e) h ∙ retEq e _
    where
    -- the action of fst on paths is an equivalence, since fst is an embedding
    e : {A B : BAut Y} → (A ≡ B) ≃ (fst A ≡ fst B)
    e = cong fst , isEmbeddingFstΣProp (λ _ → squash₁)
    h : cong fst (BAutPath {Z = Z} {Z' = Z''} (p ∙ q))
      ≡ cong fst (BAutPath {Z = Z} {Z' = Z'} p ∙ BAutPath {Z = Z'} {Z' = Z''} q)
    h = sym (cong-∙ fst (BAutPath {Z = Z} {Z' = Z'} p) (BAutPath {Z = Z'} {Z' = Z''} q))

  -- By univalence, paths in BAut Y are equivalences of the underlying types
  BAutPath≃Equiv : {Z Z' : BAut Y} → (Z ≡ Z') ≃ (fst Z ≃ fst Z')
  BAutPath≃Equiv = compEquiv BAutPath≃TypePath univalence

  -- The path in BAut Y induced by an equivalence
  BAutEquivPath : {Z Z' : BAut Y} → fst Z ≃ fst Z' → Z ≡ Z'
  BAutEquivPath {Z} {Z'} e = BAutPath {Z = Z} {Z' = Z'} (ua e)

  -- Transport in the first component along such a path is the equivalence
  transportBAutEquivPath : {Z Z' : BAut Y} (e : fst Z ≃ fst Z') (z : fst Z)
    → transport (cong fst (BAutEquivPath {Z = Z} {Z' = Z'} e)) z ≡ equivFun e z
  transportBAutEquivPath e z = uaβ e z

  ----------------------------------------------------------------------------
  -- The loop space of BAut Y is the type of automorphisms of Y

  ΩBAut≃Aut : typ (Ω (BAut∙ Y)) ≃ (Y ≃ Y)
  ΩBAut≃Aut = BAutPath≃Equiv

  -- The loop induced by an automorphism
  loopBAut : Y ≃ Y → typ (Ω (BAut∙ Y))
  loopBAut = BAutEquivPath

  -- loopBAut is the inverse of the equivalence ΩBAut≃Aut
  loopBAut≡invEquiv : (e : Y ≃ Y) → invEq ΩBAut≃Aut e ≡ loopBAut e
  loopBAut≡invEquiv e = refl

  -- ΩBAut≃Aut respects the group structure: composition of automorphisms
  -- corresponds to concatenation of loops
  loopBAutComp : (e f : Y ≃ Y) → loopBAut (compEquiv e f) ≡ loopBAut e ∙ loopBAut f
  loopBAutComp e f =
    cong (BAutPath {Z = baseBAut} {Z' = baseBAut}) (uaCompEquiv e f)
    ∙ BAutPathComp baseBAut baseBAut baseBAut (ua e) (ua f)

  ----------------------------------------------------------------------------
  -- Comparison with TypeEqvTo

  -- By univalence, being merely equal to Y is the same as being merely
  -- equivalent to Y, so BAut Y is TypeEqvTo ℓ Y
  BAut≃TypeEqvTo : BAut Y ≃ TypeEqvTo ℓ Y
  BAut≃TypeEqvTo = Σ-cong-equiv-snd (λ Z → propTrunc≃ univalence)

  -- The equivalence does not change the underlying type
  BAut≃TypeEqvTo-fst : (Z : BAut Y) → fst (equivFun BAut≃TypeEqvTo Z) ≡ fst Z
  BAut≃TypeEqvTo-fst Z = refl

  -- The base point corresponds to Y together with the identity equivalence
  BAut≃TypeEqvTo-base
    : equivFun BAut≃TypeEqvTo baseBAut ≡ (Y , ∣ idEquiv Y ∣₁)
  BAut≃TypeEqvTo-base = ΣPathP (refl , squash₁ _ _)

  ----------------------------------------------------------------------------
  -- Connectedness

  -- Every point of BAut Y is merely equal to the base point
  mereBAutPathToBase : (Z : BAut Y) → ∥ baseBAut ≡ Z ∥₁
  mereBAutPathToBase Z = PT.map (λ p → BAutPath (sym p)) (snd Z)

  isPathConnectedBAut : isContr ∥ BAut Y ∥₂
  isPathConnectedBAut .fst = ∣ baseBAut ∣₂
  isPathConnectedBAut .snd =
    ST.elim (λ _ → isProp→isSet (isSetSetTrunc _ _))
      (λ Z → PT.rec (isSetSetTrunc _ _) (cong ∣_∣₂) (mereBAutPathToBase Z))

  isConnectedBAut : isConnected 2 (BAut Y)
  isConnectedBAut =
    isOfHLevelRespectEquiv 0 (isoToEquiv setTruncTrunc2Iso) isPathConnectedBAut
