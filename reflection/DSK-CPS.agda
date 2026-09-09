module DSK-CPS where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DSK
import CPS

-- CPS translation

cpskDepth : DSK.Depth → CPS.Depth
cpskDepth DSK.shallow = CPS.shallow
cpskDepth DSK.deep = CPS.deep

interleaved mutual
  cpskV  : {var : Set} 
         → DSK.value[ var ] 
         → CPS.value[ var ]
  cpskP  : {μ : CPS.Mode}
         → {var : Set} 
         → DSK.comp[ var ] 
         → CPS.cont[ var ] μ 
         → CPS.mcont[ var ] μ
         → CPS.term[ var ]
  cpskF  : {var : Set}
         → {μ : CPS.Mode}
         → DSK.PCtx[ var ]
         → CPS.cont[ var ] μ
         → CPS.cont[ var ] μ

  -- value translation V†
  --- x† = x
  cpskV (DSK.Var x) = CPS.Var x
  --- n† = n
  cpskV (DSK.Num n) = CPS.Num n
  --- (λx. P)† = λx. λj. λm. (P : j : m)
  cpskV (DSK.Fun f) = CPS.Fun (λ x → cpskP (f x) CPS.JVar CPS.MVar)

  -- computation translation (P : J : M)
  --- return V : J : M = J V† M
  cpskP (DSK.Return v)   j m = CPS.Send j (cpskV v) m
  --- V W : J : M = V† W† J M
  cpskP (DSK.App v w)    j m = CPS.App (cpskV v) (cpskV w) j m
  --- V + W : J : M = J (V† + W†) M
  cpskP (DSK.Add v w)    j m = CPS.Add j (cpskV v) (cpskV w) m
  --- (let x = P in Q) : J : M = P : (Kq :: J) : M 
  ---   where Kq = λv. λj. λm. (Q[v/x] : j : m)
  cpskP (DSK.Let p q)    j m = cpskP p
                                  (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) 
                                  m
  --- (handleᵈ P with {x → Qret; x, k → Qop}) : J : M = P : () : (<J, d, Kret, Hop> :: M)
  ---   where Kret = λv. λj. λm. (Qret[v/x]) : j : m
  ---     and Hop  = λv. λr. λj. λm. (Qop[v/x, r/k] : j : m)
  cpskP (DSK.Handle d p Qret Qop) j m = cpskP p 
                                        CPS.JNil
                                        (CPS.MCons j (cpskDepth d)
                                          (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar)) 
                                          (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) 
                                        m)
  --- op V : J : M = M @ V† J
  cpskP (DSK.Op v)       j m = CPS.Op m (cpskV v) j


  -- Pure context translation (F : J)
  -- [] : j = j 
  cpskF DSK.FHole j = j
  -- F[let x = [] in P] : j 
  --  = (λx. λj. λm. P : j : m) :: (F : j) 
  cpskF (DSK.FLet f p) j = CPS.JCons (CPS.KFun (λ x → cpskP (p x) CPS.JVar CPS.MVar)) (cpskF f j)


-- top level translation
cpsk : {var : Set} → DSK.comp[ var ] → CPS.term[ var ] 
cpsk p = cpskP p CPS.JVar CPS.MVar
