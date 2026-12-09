module Cubical.Algebra.OrderedAbGroup.Instances.Int where

open import Cubical.Foundations.Prelude

open import Cubical.Algebra.OrderedAbGroup.Base
open import Cubical.Algebra.OrderedCommRing
open import Cubical.Algebra.OrderedCommRing.Instances.Int

ℤOrderedAbGroup : OrderedAbGroup ℓ-zero ℓ-zero
ℤOrderedAbGroup = OrderedCommRing→OrderedAbGroup ℤOrderedCommRing
