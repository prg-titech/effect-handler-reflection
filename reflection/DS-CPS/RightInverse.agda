module DS-CPS.RightInverse where 

import DS
import DSK
import CPS
import DS-DSK.RightInverse
import DSK-CPS.RightInverse

open import DS-DSK using (kn)
open import DSK-DS using (embP)
open import DSK-CPS using (cpsk)
open import CPS-DSK using (dskP)
open import DS-CPS
open import CPS-DS

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning

correctP  : {var : Set}
          → (p : CPS.term[ var ])
          → cps (ds p) ≡ p
correctP p = 
  begin
      cps (ds p)
    ≡⟨ refl ⟩
      cpsk (kn (embP (dskP p)))
    ≡⟨ cong cpsk (DS-DSK.RightInverse.correctP (dskP p)) ⟩
      cpsk (dskP p)
    ≡⟨ DSK-CPS.RightInverse.correctP p ⟩ 
      p
    ∎
