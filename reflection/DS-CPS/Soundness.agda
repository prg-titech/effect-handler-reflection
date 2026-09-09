module DS-CPS.Soundness where 

import DS
import DSK
import CPS

open import DS-DSK using (kn)
open import DSK-DS using (embP)
open import DSK-CPS using (cpsk) 
open import CPS-DSK using (dskP)
open import DS-CPS
open import CPS-DS

open import DSK-CPS.Soundness using () 
  renaming (soundness to dsk-cps-soundness)

open import DS-DSK.Soundness using ()
  renaming (correctM to ds-dsk-soundness)

open import Relation.Binary.PropositionalEquality

correctM  : {var : Set}
          → {m n : DS.term[ var ]}
          → DS.Reduce m n 
          → CPS.Reduce (cps m) (cps n)

correctM {m = m} {n} red = 
  begin
      cps m
    ≡⟨ refl ⟩
      cpsk (kn m)
    ⟶⟨ dsk-cps-soundness {μ = CPS.current} (ds-dsk-soundness red) ⟩
      cpsk (kn n)
    ≡⟨ refl ⟩ 
      cps n
    ∎
    where open CPS.Reasoning
