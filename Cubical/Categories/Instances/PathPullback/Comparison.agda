{-
  Universal.pair gives the same functor as the displayed construction.
  Their actions on objects and morphisms agree definitionally.
-}
module Cubical.Categories.Instances.PathPullback.Comparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.Data.Equality as Eq
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Displayed.Instances.Path
open import Cubical.Categories.Displayed.Section.Base using (reindS')
import Cubical.Categories.Displayed.Instances.Reindex.Base as R
import Cubical.Categories.Instances.TotalCategory.Properties as TC
open import Cubical.Categories.Instances.PathPullback

module _ {ℓL ℓL' ℓM ℓM' ℓR ℓR' ℓX ℓX'}
         {L : Category ℓL ℓL'} {M : Category ℓM ℓM'}
         {R : Category ℓR ℓR'} {X : Category ℓX ℓX'}
         (F : Functor L M) (G : Functor R M) where
  private module P = PathPullback F G
  open P.Universal X

  pair≡intro : (U : Functor X L) (V : Functor X R) (p : F ∘F U ≡ G ∘F V) →
    pair (U , V , p) ≡ TC.intro (U ,F V)
      (R.introS (U ,F V) (reindS' (Eq.refl , Eq.refl) (PathReflection⁻ p)))
  pair≡intro U V p = Functor≡ (λ _ → refl) (λ _ → refl)
