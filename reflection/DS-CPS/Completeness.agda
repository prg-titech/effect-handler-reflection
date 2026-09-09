module DS-CPS.Completeness where 

import DS
import DSK
import CPS

open import DS-DSK using (kn)
open import DSK-DS using (embP)
open import DSK-CPS using (cpsk) 
open import CPS-DSK using (dskP)
open import DS-CPS
open import CPS-DS

open import DSK-CPS.Completeness using () 
  renaming (correctP to dsk-cps-completeness)

open import DS-DSK.Completeness using ()
  renaming (correctP to ds-dsk-completeness)

open import Relation.Binary.PropositionalEquality

correctP  : {var : Set}
          → {p q : CPS.term[ var ]}
          → CPS.Reduce p q 
          → DS.Reduce (ds p) (ds q)
correctP {p = p} {q} red = 
  begin
    ds p
  ≡⟨ refl ⟩
    embP (dskP p)
  ⟶⟨ ds-dsk-completeness (dsk-cps-completeness red) ⟩
    embP (dskP q)
  ≡⟨ refl ⟩ 
    ds q
  ∎
  where open DS.Reasoning
  
