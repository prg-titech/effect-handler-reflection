module CPS-DS where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DS
import CPS
open import DSK-DS
open import CPS-DSK

-- DS translation
-- P# = (P ◇)◁
ds : {var : Set} → CPS.term[ var ] → DS.term[ var ]
ds P = embP (dskP P)
