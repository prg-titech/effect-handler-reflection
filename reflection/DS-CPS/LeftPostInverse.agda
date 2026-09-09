module DS-CPS.LeftPostInverse where 

import DS
import DSK
import CPS
import DS-DSK.LeftPostInverse
import DSK-CPS.LeftInverse

open import DS-DSK using (kn)
open import DSK-DS using (embP)
open import DSK-CPS using (cpsk)
open import CPS-DSK using (dskP)
open import DS-CPS
open import CPS-DS

open import Relation.Binary.PropositionalEquality

correctP  : {var : Set}
          → (m : DS.term[ var ])
          → DS.Reduce m (ds (cps m))
correctP m =
  begin
      m
    ⟶⟨ DS-DSK.LeftPostInverse.correctM m ⟩
      embP (kn m)
    ≡⟨ cong embP (sym (DSK-CPS.LeftInverse.left-inverse (kn m))) ⟩
      embP (dskP (cpsk (kn m)))
    ≡⟨ refl ⟩ 
      ds (cps m)
    ∎
    where open DS.Reasoning
