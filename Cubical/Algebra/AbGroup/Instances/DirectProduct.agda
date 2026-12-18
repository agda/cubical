module Cubical.Algebra.AbGroup.Instances.DirectProduct where

open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.DirProd
open import Cubical.Algebra.AbGroup.Instances.Unit
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

-- Iterated direct product Gᵐ
dirProdAbIt : ∀ {ℓ} (m : ℕ) (G : AbGroup ℓ) → AbGroup ℓ
dirProdAbIt zero G = UnitAbGroup
dirProdAbIt (suc m) G = dirProdAb G (dirProdAbIt m G)
