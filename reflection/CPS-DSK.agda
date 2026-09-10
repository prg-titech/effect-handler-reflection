module CPS-DSK where 

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DSK
import CPS

dskDepth : CPS.Depth → DSK.Depth
dskDepth CPS.deep = DSK.deep
dskDepth CPS.shallow = DSK.shallow

-- DSKernel translation ◇
interleaved mutual
  dskV : {var : Set} → CPS.value[ var ] → DSK.value[ var ]
  dskP : {var : Set} → CPS.term[ var ] → DSK.comp[ var ]
  dskK : {var : Set} → CPS.frame[ var ] → DSK.PCtx[ var ]
  dskJ : {var : Set} → {μ : CPS.Mode} → CPS.cont[ var ] μ → DSK.PCtx[ var ]
  dskM : {var : Set} → {μ : CPS.Mode} → CPS.mcont[ var ] μ → DSK.MCtx[ var ]
  dskH : {var : Set} → CPS.handler[ var ] → (var → var → DSK.comp[ var ])
  dskHret : {var : Set} → CPS.frame[ var ] → (var → DSK.comp[ var ])

  -- Value translation ♮
  --- x♮ = x 
  dskV (CPS.Var x) = DSK.Var x
  --- n♮ = n 
  dskV (CPS.Num n) = DSK.Num n
  --- (λx. λj. λm. P)♮ = λx. P♯
  dskV (CPS.Fun p) = DSK.Fun (λ x → dskP (p x))

  -- Term translation ♯
  --- (J V M)♯ = M♯♯[ J♭♭[ return V♮ ] ]
  dskP (CPS.Send j v m) = DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v)))
  --- (J (V + W) M)♯ = M♯♯[ J♭♭[ V♮ + W♮ ] ] 
  dskP (CPS.Add j v w m) = DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
  --- (V W J M)♯ = M♯♯[ J♭♭[ V♮ W♮ ] ]
  dskP (CPS.App v w j m) = DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
  --- (M @ V J)♯ = M♯♯[ J♭♭[ op V♮ ] ]
  dskP (CPS.Op m v j) = DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v)))

  -- Continuation frame translation ♭ 
  --- (λx. λj. λm. P)♭ = (let x = [] in P♯)
  dskK (CPS.KFun p) = DSK.FLet DSK.FHole (λ x → dskP (p x))

  -- Handler translation ‡ 
  --- (λv. λr. λj. λm. P)‡ = v, r → P♯
  dskH (CPS.HFun h) = λ v r → dskP (h v r)
  --- (̌λv. λj. λm. P)‡ = v → P♯
  dskHret (CPS.KFun p) = λ x → dskP (p x)

  -- Continuation translation ♭♭ 
  --- j♭♭ = [] 
  dskJ CPS.JVar = DSK.FHole
  --- ()♭♭ = [] 
  dskJ CPS.JNil = DSK.FHole
  --- (K :: J)♭♭ = J♭♭[ K♭ ]
  dskJ (CPS.JCons (CPS.KFun p) j) = DSK.FLet (dskJ j) (λ x → dskP (p x))

  -- Meta-continuation translation ♯♯
  --- m♯♯ = [] 
  dskM CPS.MVar = DSK.MHole
  --- (<J, d, K, H> :: M)♯♯ = M♯♯[ J♭♭ [handleᵈ [] with K‡ H‡] ] 
  dskM (CPS.MCons j d k h m) = DSK.MHandle (dskM m) (dskJ j) (dskDepth d) (dskHret k) (dskH h) 