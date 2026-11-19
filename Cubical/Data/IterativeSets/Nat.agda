-- This module provides the Von-Neumann encoding of the natural numbers
-- i.e. 0 = ∅, suc n = n ⊎ {n}

module Cubical.Data.IterativeSets.Nat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Fiberwise
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Functions.Fibration
open import Cubical.Functions.Embedding
open import Cubical.Data.Empty renaming (elim to ⊥-elim ; elim* to ⊥*-elim)
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Functions.FunExtEquiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Fin as Fin
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Sigma
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-IdL-⊥*-≃) public
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Sum as ⊎ using (isEmbeddingPair)

open import Cubical.Homotopy.Base

open import Cubical.Data.IterativeMultisets.Base renaming (index to index-∞ ; elements to elements-V∞)
open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty

private
  variable
    ℓ ℓ' ℓ'' : Level
    A A' : Type ℓ
    B B' : A → Type ℓ

private
  opaque
    isEmbedding-suc⁰ : (x : V⁰ {ℓ})
                     → isEmbedding (⊎.rec (elements x) (λ (_ : Unit* {ℓ}) → x))
    isEmbedding-suc⁰ x = isEmbeddingPair (elements x) (λ _ → x)
                           (isEmbedding-elements x)
                           (isEmbedding-isProp→isSet isPropUnit* isSetV⁰ (λ _ → x))
                           (λ a _ p → ∈⁰-irrefl (a , p))

-- suc x = x ⊎ {x}
suc⁰ : {ℓ : Level} → V⁰ {ℓ} → V⁰ {ℓ}
suc⁰ {ℓ} x = fromEmb E
  where
    E : Embedding (V⁰ {ℓ}) ℓ
    E .fst = El⁰ x ⊎ Unit* {ℓ}
    E .snd .fst = ⊎.rec (elements x) (λ _ → x)
    E .snd .snd = isEmbedding-suc⁰ x

vonNeumannEncoding : ℕ* {ℓ} → V⁰ {ℓ}
vonNeumannEncoding (lift zero) = empty⁰
vonNeumannEncoding (lift (suc x)) = suc⁰ (vonNeumannEncoding (lift x))

El⁰-suc⁰≡El⁰⊎Unit* : {x : V⁰ {ℓ}} → El⁰ {ℓ} (suc⁰ x) ≡ (El⁰ x ⊎ Unit* {ℓ})
El⁰-suc⁰≡El⁰⊎Unit* = refl

El⁰-vNE-suc≡El⁰-vNE⊎Unit* : (n : ℕ) → El⁰ {ℓ} (vonNeumannEncoding (lift (suc n)))
                                      ≡ (El⁰ {ℓ} (vonNeumannEncoding (lift n))) ⊎ Unit* {ℓ}
El⁰-vNE-suc≡El⁰-vNE⊎Unit* n = El⁰-suc⁰≡El⁰⊎Unit* {x = vonNeumannEncoding (lift n)}

El⁰-vNE-suc≃El⁰-vNE⊎Unit* : (n : ℕ) → El⁰ {ℓ} (vonNeumannEncoding (lift (suc n)))
                                      ≃ (El⁰ {ℓ} (vonNeumannEncoding (lift n))) ⊎ Unit* {ℓ}
El⁰-vNE-suc≃El⁰-vNE⊎Unit* = pathToEquiv ∘ El⁰-vNE-suc≡El⁰-vNE⊎Unit*

private
  module _ where
    fsuc-predFin-ret : (m : ℕ) → retract (fsuc {k = suc m}) (predFin m)
    fsuc-predFin-ret _ (zero , _) = refl
    fsuc-predFin-ret _ (suc _ , _) = refl

    fsuc-predFin-quasi-sec : (m : ℕ) → (x : Fin (suc (suc m)))
                              → ¬ x ≡ fzero → fsuc (predFin m x) ≡ x
    fsuc-predFin-quasi-sec _ (zero , _) x≢0 = ⊥-elim (x≢0 refl)
    fsuc-predFin-quasi-sec _ (suc _ , _) _ = refl

-- the von-Neumann encoding of `n` is precisely a finite set with `n` elements
vonNeumannindex≃Fin : (n : ℕ) → (El⁰ (vonNeumannEncoding {ℓ} (lift n)) ≃ Fin n)
vonNeumannindex≃Fin {ℓ} = elim+2 case0 case1 caseSuc
  where
    case0 : El⁰ (vonNeumannEncoding (lift 0)) ≃ Fin 0
    case0 = uninhabEquiv (λ ()) ¬Fin0

    case1 : El⁰ (vonNeumannEncoding (lift 1)) ≃ Fin 1
    case1 = compEquiv (compEquiv ⊎-IdL-⊥*-≃ (invEquiv LiftEquiv)) Unit≃Fin1

    caseSuc : (n : ℕ) → El⁰ (vonNeumannEncoding (lift (suc n))) ≃ Fin (suc n) →
                          El⁰ (vonNeumannEncoding (lift (suc (suc n)))) ≃ Fin (suc (suc n))
    caseSuc n indHyp = compEquiv (El⁰-vNE-suc≃El⁰-vNE⊎Unit* (suc n)) (isoToEquiv isom)
      where
        isom : Iso (El⁰ (vonNeumannEncoding (lift (suc n))) ⊎ Unit*) (Fin (suc (suc n)))
        isom .Iso.fun (inl x) = fsuc (indHyp .fst x)
        isom .Iso.fun (inr x) = fzero
        isom .Iso.inv (zero , _) = inr tt*
        isom .Iso.inv (suc m , sucm<sucsucn) = inl (invEq indHyp (predFin n (suc m , sucm<sucsucn)))
        isom .Iso.sec (zero , _) = refl
        isom .Iso.sec (suc m , sucm<sucsucn) = cong fsuc (secEq indHyp (predFin n (suc m , sucm<sucsucn)))
                                                ∙ fsuc-predFin-quasi-sec n (suc m , sucm<sucsucn) λ p → fznotfs (sym p)
        isom .Iso.ret (inl x) = cong inl (retEq indHyp x)
        isom .Iso.ret (inr x) = refl

private
  opaque
    isEmbedding-vonNeumannEncoding : isEmbedding (vonNeumannEncoding {ℓ})
    isEmbedding-vonNeumannEncoding {ℓ} = injEmbedding isSetV⁰ (λ {w} {x} → isinj w x)
      where
        isinj : (w x : ℕ* {ℓ}) → vonNeumannEncoding w ≡ vonNeumannEncoding x → w ≡ x
        isinj (lift n) (lift m) p = liftExt (Fin-inj n m (ua (compEquiv
                                      (invEquiv (vonNeumannindex≃Fin n))
                                      (compEquiv (pathToEquiv (cong index p)) (vonNeumannindex≃Fin m)))))

ℕ⁰ : V⁰ {ℓ}
ℕ⁰ {ℓ} = fromEmb E
    where
        E : Embedding (V⁰ {ℓ}) ℓ
        E .fst = ℕ* {ℓ}
        E .snd .fst = vonNeumannEncoding {ℓ}
        E .snd .snd = isEmbedding-vonNeumannEncoding

ℕ⁰Isℕ* : El⁰ (ℕ⁰ {ℓ}) ≡ ℕ* {ℓ}
ℕ⁰Isℕ* = refl
