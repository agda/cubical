module Cubical.Data.IterativeSets.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Homotopy.Base
open import Cubical.Foundations.Transport

open import Cubical.Data.IterativeMultisets.Base renaming (index to index∞ ; elements to elements-V∞)
open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.OrderedPair

private
  module _ {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} (f : A → B) where
    Inj : Type (ℓ-max ℓ ℓ')
    Inj = {x y : A} → f x ≡ f y → x ≡ y

module GraphElements {ℓ : Level} {x : V⁰ {ℓ}} {y : El⁰ {ℓ} x → V⁰ {ℓ}} where
  graphEl⁰ : ((a : El⁰ {ℓ} x) → El⁰ {ℓ} (y a)) → El⁰ x → V⁰ {ℓ}
  graphEl⁰ Φ a = ⟨ elements x a , elements (y a) (Φ a) ⟩⁰

  module FstConst (Φ : (a : El⁰ {ℓ} x) → El⁰ {ℓ} (y a)) where
    inj : Inj (graphEl⁰ Φ)
    inj {a} {b} p = isEmbedding→Inj
                      {A = El⁰ x} {B = V⁰ {ℓ}} {f = elements x}
                      (isEmbedding-elements x) a b
                        (fst (orderedPair⁰≡orderedPair⁰
                          {x = elements x a} {y = elements (y a) (Φ a)}
                          {a = elements x b} {b = elements (y b) (Φ b)} .fst p))

    opaque
      emb : isEmbedding (graphEl⁰ Φ)
      emb = injEmbedding {A = El⁰ x} {B = V⁰ {ℓ}} isSetV⁰ inj

  graphEl⁰-inj' : (Φ Ψ : (a : El⁰ {ℓ} x) → El⁰ {ℓ} (y a)) (a : El⁰ x)
                   → graphEl⁰ Φ ≡ graphEl⁰ Ψ → Φ a ≡ Ψ a
  graphEl⁰-inj' Φ Ψ a p = isEmbedding→Inj {A = index (y a)} {B = V⁰}
                                          (isEmbedding-elements (y a)) (Φ a) (Ψ a) els≡₂
    where
      p' : graphEl⁰ Φ a ≡ graphEl⁰ Ψ a
      p' = funExt⁻ p a

      els≡ : (elements x a ≡ elements x a) ×
         (elements (y a) (Φ a) ≡ elements (y a) (Ψ a))
      els≡ = orderedPair⁰≡orderedPair⁰ {x = elements x a} {y = elements (y a) (Φ a)}
                                    {a = elements x a} {b = elements (y a) (Ψ a)} .fst p'
      els≡₂ : elements (y a) (Φ a) ≡ elements (y a) (Ψ a)
      els≡₂ = els≡ .snd

  graphEl⁰-inj : Inj graphEl⁰
  graphEl⁰-inj {Φ} {Ψ} p = funExt λ a → graphEl⁰-inj' Φ Ψ a p

  graphEl⁰-emb : isEmbedding graphEl⁰
  graphEl⁰-emb = injEmbedding {A = (a : El⁰ x) → El⁰ (y a)} {B = El⁰ x → V⁰} {f = graphEl⁰}
                              (isSet→ {A' = V⁰ {ℓ}} {A = El⁰ {ℓ} x} (isSetV⁰ {ℓ})) graphEl⁰-inj

module Graph {ℓ : Level} {x : V⁰ {ℓ}} {y : El⁰ {ℓ} x → V⁰ {ℓ}} where
  open GraphElements {ℓ} {x} {y}

  graph⁰ : ((a : El⁰ {ℓ} x) → El⁰ {ℓ} (y a)) → V⁰ {ℓ}
  graph⁰ Φ = fromEmb E
    where
      E : Embedding V⁰ ℓ
      E .fst = El⁰ x
      E .snd .fst = graphEl⁰ Φ
      E .snd .snd = FstConst.emb Φ

  graph⁰-inj : Inj graph⁰
  graph⁰-inj {Φ} {Ψ} p = graphEl⁰-inj P
    where
      F₂ : (z : V⁰) → z ∈⁰ graph⁰ Ψ → z ∈⁰ graph⁰ Φ
      F₂ = ≡V⁰-≃-≃V⁰ {x = graph⁰ Φ} {y = graph⁰ Ψ} .fst p .snd

      -- matching on the membership proof typechecks much faster than projecting from it
      pointwise : (a : El⁰ x) → graphEl⁰ Ψ a ∈⁰ graph⁰ Φ → graphEl⁰ Φ a ≡ graphEl⁰ Ψ a
      pointwise a (a' , q) = subst (λ m → graphEl⁰ Φ m ≡ graphEl⁰ Ψ a) a'≡a q
        where
          els≡ : elements x a' ≡ elements x a
          els≡ = orderedPair⁰≡orderedPair⁰ {x = elements x a'} {y = elements (y a') (Φ a')}
                                           {a = elements x a } {b = elements (y a)  (Ψ a) } .fst q .fst

          a'≡a : a' ≡ a
          a'≡a = isEmbedding→Inj {A = El⁰ x} {B = V⁰ {ℓ}} {f = elements x}
                  (isEmbedding-elements x) a' a els≡

      P : graphEl⁰ Φ ≡ graphEl⁰ Ψ
      P = funExt λ a → pointwise a (F₂ (graphEl⁰ Ψ a) (a , refl))

  opaque
    graph⁰-emb : isEmbedding graph⁰
    graph⁰-emb = injEmbedding {A = (a : El⁰ x) → El⁰ (y a)} {B = V⁰} {f = graph⁰} (isSetV⁰ {ℓ}) graph⁰-inj

private
  variable
    ℓ : Level

Π⁰ : (x : V⁰ {ℓ}) → (El⁰ x → V⁰ {ℓ}) → V⁰ {ℓ}
Π⁰ {ℓ} x y = fromEmb E
  where
    E : Embedding V⁰ ℓ
    E .fst = (a : El⁰ x) → El⁰ (y a)
    E .snd .fst = Graph.graph⁰ {ℓ} {x} {y}
    E .snd .snd = Graph.graph⁰-emb {ℓ} {x} {y}

El⁰Π⁰isΠ : {x : V⁰ {ℓ}} {y : El⁰ x → V⁰ {ℓ}} → El⁰ (Π⁰ x y) ≡ ((a : El⁰ x) → El⁰ (y a))
El⁰Π⁰isΠ = refl

_→⁰_ : V⁰ {ℓ} → V⁰ {ℓ} → V⁰ {ℓ}
x →⁰ y = Π⁰ x (λ _ → y)

El⁰→⁰is→ : {x y : V⁰ {ℓ}} → El⁰ (x →⁰ y) ≡ (El⁰ x → El⁰ y)
El⁰→⁰is→ = refl
