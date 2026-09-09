module DS-CPS where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DS
import CPS
open import DS-DSK
open import DSK-CPS

-- CPS translation

cps : {var : Set} → DS.term[ var ] → CPS.term[ var ]
cps M = cpsk (kn M)
