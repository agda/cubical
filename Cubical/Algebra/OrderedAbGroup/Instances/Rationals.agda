module Cubical.Algebra.OrderedAbGroup.Instances.Rationals where

open import Cubical.Foundations.Prelude

open import Cubical.Algebra.OrderedAbGroup.Base
open import Cubical.Algebra.OrderedCommRing
open import Cubical.Algebra.OrderedCommRing.Instances.Rationals

ℚOrderedAbGroup : OrderedAbGroup ℓ-zero ℓ-zero
ℚOrderedAbGroup = OrderedCommRing→OrderedAbGroup ℚOrderedCommRing
