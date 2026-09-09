module DSK-CPS.Soundness where 

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality
-- open ≡-Reasoning

import DSK 
import CPS 
open import DSK-CPS
open import CPS-DSK
open import Extensionality
-- open CPS.Reasoning

-- substitution lemmas
interleaved mutual
  -- P[V/x] = P', J[V†/x] = J', M[V†/x] = M' implies  (P : J : M)[V†/x] = P' : J' : M'
  cps-subst : {var : Set}
            → {μ  : CPS.Mode}
            → {p  : var → DSK.comp[ var ]}
            → {p' : DSK.comp[ var ]}
            → {v  : DSK.value[ var ]}
            → {j  : var → CPS.cont[ var ] μ}
            → {j' : CPS.cont[ var ] μ}
            → {m  : var → CPS.mcont[ var ] μ}
            → {m' : CPS.mcont[ var ] μ}
            → (subp : DSK.Subst p v p')
            → (subj : CPS.VSubstJ j (cpskV v) j')
            → (subm : CPS.VSubstM m (cpskV v) m')
            → CPS.VSubst
                (λ x → cpskP (p x) (j x) (m x))
                (cpskV v)
                (cpskP p' j' m') 
  
  -- V[V'/x] = W implies (V†)[V'† /x] = W† 
  cps-substV : {var : Set}
            → {p : var → DSK.value[ var ]}
            → {v p' : DSK.value[ var ]}
            → (subv : DSK.SubstV p v p')
            → CPS.VSubstV
                (λ x → cpskV (p x))
                (cpskV v)
                (cpskV p')

  cps-subst (DSK.sReturn v) j m = CPS.sSend j (cps-substV v) m
  cps-subst (DSK.sApp v w) j m = CPS.sApp (cps-substV v) (cps-substV w) j m
  cps-subst (DSK.sAdd v w) j m = CPS.sAdd j (cps-substV v) (cps-substV w) m
  cps-subst (DSK.sLet p q) j m = cps-subst p 
                                  (CPS.sJCons 
                                    (CPS.sKFun λ x → cps-subst (q x) CPS.sJVar CPS.sMVar) j) m
  cps-subst (DSK.sHandle p r h) j m = cps-subst p CPS.sJNil 
                                      (CPS.sMCons j 
                                        (CPS.sKFun λ x → cps-subst (r x) CPS.sJVar CPS.sMVar)
                                        (CPS.sHFun λ x k → cps-subst (h x k) CPS.sJVar CPS.sMVar) m)
  cps-subst (DSK.sOp v) j m = CPS.sOp m (cps-substV v) j

  cps-substV DSK.sVar= = CPS.sVar=
  cps-substV DSK.sVar≠ = CPS.sVar≠
  cps-substV DSK.sNum  = CPS.sNum
  cps-substV (DSK.sFun f) = CPS.sFun λ x → cps-subst (f x) CPS.sJVar CPS.sMVar

-- P[V/x, W/k] = Q implies (P : j : m)[V†/x, W†/k] = Q : j : m
cps-subst2  : {var : Set}
            → {p : var → var → DSK.comp[ var ]}
            → {v w : DSK.value[ var ]}
            → {q : DSK.comp[ var ]}
            → (sub : DSK.Subst2 p v w q)
            → CPS.VSubst2 (λ x k → cpskP (p x k) CPS.JVar CPS.MVar)
                          (cpskV v) (cpskV w)
                          (cpskP q CPS.JVar CPS.MVar)
cps-subst2 (DSK.sSubst2 s1 s2) = CPS.sSubst2 
          (λ k → cps-subst (s1 k) CPS.sJVar CPS.sMVar) 
          (cps-subst s2 CPS.sJVar CPS.sMVar)

-- (P : j₀ : m₀)[J/j, M/m] = P : j₀[J/j] : m₀[J/j, M/m]
cps-JMsubst-general : {var : Set}
        → {μ ν : CPS.Mode}
        → (p   : DSK.comp[ var ])
        → (j₀  : CPS.cont[ var ]  ν)
        → (m₀  : CPS.mcont[ var ] ν)
        → (j   : CPS.cont[ var ]  μ)
        → (m   : CPS.mcont[ var ] μ)
        → CPS.JMSubst (cpskP p j₀ m₀) j m
        ≡ cpskP p (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)

-- In particular, (P : j : m)[J/j, M/m] = P : J : M
cps-JMsubst : {var : Set}
            → {μ : CPS.Mode}
            → (p : DSK.comp[ var ])
            → (j : CPS.cont[ var ] μ)
            → (m : CPS.mcont[ var ] μ)
            → CPS.JMSubst (cpskP p CPS.JVar CPS.MVar) j m
            ≡ cpskP p j m 

cps-JMsubst-general (DSK.Return v) j₀ m₀ j m = 
  begin
    CPS.JMSubst (cpskP (DSK.Return v) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.Send (CPS.JSubstJ j₀ j) (cpskV v) (CPS.JMSubstM m₀ j m)
  ≡⟨ refl ⟩
    cpskP (DSK.Return v) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ∎
  where open ≡-Reasoning
cps-JMsubst-general (DSK.App v w) j₀ m₀ j m =
  begin
    CPS.JMSubst (cpskP (DSK.App v w) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.App (cpskV v) (cpskV w) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ≡⟨ refl ⟩
    cpskP (DSK.App v w) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ∎ 
  where open ≡-Reasoning
cps-JMsubst-general (DSK.Add v w) j₀ m₀ j m =
  begin
    CPS.JMSubst (cpskP (DSK.Add v w) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.Add (CPS.JSubstJ j₀ j) (cpskV v) (cpskV w) (CPS.JMSubstM m₀ j m)
  ≡⟨ refl ⟩
    cpskP (DSK.Add v w) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ∎ 
  where open ≡-Reasoning
cps-JMsubst-general (DSK.Let p q) j₀ m₀ j m =
  begin
    CPS.JMSubst (cpskP (DSK.Let p q) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.JMSubst
      (cpskP p
       (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j₀) m₀)
      j m
  ≡⟨ cps-JMsubst-general p (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j₀) m₀ j m ⟩
    cpskP p
      (CPS.JSubstJ
       (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j₀) j)
      (CPS.JMSubstM m₀ j m)
  ≡⟨ refl ⟩
    cpskP p
      (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar))
       (CPS.JSubstJ j₀ j))
      (CPS.JMSubstM m₀ j m)
  ≡⟨ refl ⟩
    cpskP (DSK.Let p q) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ∎
  where open ≡-Reasoning
cps-JMsubst-general (DSK.Op v) j₀ m₀ j m = 
  begin
    CPS.JMSubst (cpskP (DSK.Op v) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.Op (CPS.JMSubstM m₀ j m) (cpskV v) (CPS.JSubstJ j₀ j)
  ≡⟨ refl ⟩
    cpskP (DSK.Op v) (CPS.JSubstJ j₀ j) (CPS.JMSubstM m₀ j m)
  ∎
  where open ≡-Reasoning
cps-JMsubst-general (DSK.Handle d p Qret Qop) j₀ m₀ j m =
  begin
    CPS.JMSubst (cpskP (DSK.Handle d p Qret Qop) j₀ m₀) j m
  ≡⟨ refl ⟩
    CPS.JMSubst
      (cpskP p CPS.JNil
       (CPS.MCons j₀ (cpskDepth d)
        (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
        (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) 
        m₀))
      j m
  ≡⟨ cps-JMsubst-general p CPS.JNil (CPS.MCons j₀ (cpskDepth d)
     (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
     (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) m₀) j m ⟩
    cpskP p CPS.JNil
      (CPS.MCons (CPS.JSubstJ j₀ j) (cpskDepth d)
       (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
       (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar))
       (CPS.JMSubstM m₀ j m))
  ≡⟨ refl ⟩
    cpskP (DSK.Handle d p Qret Qop) (CPS.JSubstJ j₀ j)
      (CPS.JMSubstM m₀ j m)
  ∎
  where open ≡-Reasoning

cps-JMsubst p j m = cps-JMsubst-general p CPS.JVar CPS.MVar j m

-- F[P] : J : M = P : (F : J) : M
cpskF-plug  : {var : Set}
          → {μ : CPS.Mode}
          → (f : DSK.PCtx[ var ])
          → (p : DSK.comp[ var ])
          → (j : CPS.cont[ var ] μ)
          → (m : CPS.mcont[ var ] μ)
          → cpskP (DSK.plug f p) j m 
          ≡ cpskP p (cpskF f j) m

cpskF-plug DSK.FHole p j m = refl
cpskF-plug (DSK.FLet f q) p j m = cpskF-plug f (DSK.Let p q) j m

-- F : j = (F : ()) >> j
cpskF-open : {var : Set}
          → (f : DSK.PCtx[ var ])
          → cpskF f CPS.JVar
          ≡ CPS.openJ (cpskF f CPS.JNil) 
cpskF-open DSK.FHole = refl
cpskF-open (DSK.FLet f p) = 
      cong (λ y → CPS.JCons (CPS.KFun (λ x → cpskP (p x) CPS.JVar CPS.MVar)) y) 
        (cpskF-open f)

interleaved mutual
  -- J →* J' implies (P : J : M) →* (P : J' : M)
  correctJ  : {var : Set}
            → {μ : CPS.Mode} 
            → {j j' : CPS.cont[ var ] μ}
            → (p : DSK.comp[ var ])
            → (m : CPS.mcont[ var ] μ)
            → (red : CPS.ReduceJ j j')
            → CPS.Reduce (cpskP p j m) (cpskP p j' m)
  -- M →* M' implies (P : J : M) →* (P : J : M')
  correctM  : {var : Set}
            → {μ : CPS.Mode} 
            → {m m' : CPS.mcont[ var ] μ}
            → (p : DSK.comp[ var ])
            → (j : CPS.cont[ var ] μ)
            → (red : CPS.ReduceM m m')
            → CPS.Reduce (cpskP p j m) (cpskP p j m')
  
  correctJ (DSK.Return v) m red = CPS.RSendJ red
  correctJ (DSK.App v w) m red = CPS.RAppJ red
  correctJ (DSK.Add v w) m red = CPS.RAddJ red
  correctJ (DSK.Let p q) m red = correctJ p m (CPS.RJConsJ red)
  correctJ (DSK.Handle d p r q) m red = correctM p CPS.JNil (CPS.RMConsJ red)
  correctJ (DSK.Op v) m red = CPS.ROpJ red

  correctM (DSK.Return v) j red = CPS.RSendM red
  correctM (DSK.App v w) j red = CPS.RAppM red
  correctM (DSK.Add v w) j red = CPS.RAddM red
  correctM (DSK.Let p q) j red = correctM p
    (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) red
  correctM (DSK.Handle d p r q) j red = correctM p CPS.JNil (CPS.RMConsM red)
  correctM (DSK.Op v) j red = CPS.ROpM red

interleaved mutual
  -- P →* Q implies (P : J : M) →* (Q : J : M)
  correctP  : {var : Set}
            → {p q : DSK.comp[ var ]}
            → {μ   : CPS.Mode}
            → (red : DSK.Reduce p q) 
            → (j   : CPS.cont[ var ] μ)
            → (m   : CPS.mcont[ var ] μ)
            → CPS.Reduce (cpskP p j m) (cpskP q j m)
  -- V →* W implies V† →* W†
  correctV  : {var : Set}
            → {v w : DSK.value[ var ]}
            → (red : DSK.ReduceV v w)
            → CPS.ReduceV (cpskV v) (cpskV w)
  -- P →* Q implies (λx. λj. λm. P) →* (λx. λj. λm. Q)
  correctK  : {var : Set}
            → {p q : var → DSK.comp[ var ]}
            → ((x : var) → DSK.Reduce (p x) (q x))
            → CPS.ReduceK
                (CPS.KFun λ x →
                  cpskP (p x) CPS.JVar CPS.MVar)
                (CPS.KFun λ x →
                  cpskP (q x) CPS.JVar CPS.MVar)
  -- P →* Q implies (λv. λr. λj. λm. P) →* (λv. λr. λj. λm. Q)
  correctH  : {var : Set}
            → {p q : var → var → DSK.comp[ var ]}
            → ((x k : var) → DSK.Reduce (p x k) (q x k))
            → CPS.ReduceH 
                (CPS.HFun λ v r → cpskP (p v r) CPS.JVar CPS.MVar)
                (CPS.HFun λ v r → cpskP (q v r) CPS.JVar CPS.MVar)
  correctH red = CPS.RHFun λ v r → correctP (red v r) CPS.JVar CPS.MVar

  correctV DSK.REtaV = CPS.REtaV
  correctV (DSK.RFun f) = CPS.RFun λ x → correctP (f x) CPS.JVar CPS.MVar
  correctV DSK.RId = CPS.RId
  correctV (DSK.RTrans u v w v₁ v₂) = CPS.RTrans (cpskV u) (cpskV v) (cpskV w) (correctV v₁) (correctV v₂)

  correctK red = CPS.RKFun λ x → correctP (red x) CPS.JVar CPS.MVar
  
  correctP {q = q} (DSK.RBetaV {p} {v} sub) j m =
    begin
      cpskP (DSK.App (DSK.Fun p) v) j m
    ≡⟨ refl ⟩
      CPS.App (CPS.Fun (λ x → cpskP (p x) CPS.JVar CPS.MVar)) (cpskV v) j m
    ⟶⟨ CPS.RBetaV (cps-subst sub CPS.sJVar CPS.sMVar) ⟩
      CPS.JMSubst (cpskP q CPS.JVar CPS.MVar) j m
    ≡⟨ cps-JMsubst q j m ⟩
      cpskP q j m
    ∎
    where open CPS.Reasoning
  correctP {q = q} (DSK.RBetaLet {p} {v} sub) j m =
    begin
      cpskP (DSK.Let (DSK.Return v) p) j m
    ≡⟨ refl ⟩
      CPS.Send
        (CPS.JCons (CPS.KFun (λ v → cpskP (p v) CPS.JVar CPS.MVar)) j)
        (cpskV v) m
    ⟶⟨ CPS.RBetaLet (cps-subst sub CPS.sJVar CPS.sMVar) ⟩
      CPS.JMSubst (cpskP q CPS.JVar CPS.MVar) j m
    ≡⟨ cps-JMsubst q j m ⟩
      cpskP q j m
    ∎
    where open CPS.Reasoning
  correctP {q = q} (DSK.REtaLet {p}) j m =
    begin
      cpskP (DSK.Let q (λ x → DSK.Return (DSK.Var x))) j m
    ≡⟨ refl ⟩
      cpskP q
        (CPS.JCons
         (CPS.KFun (λ v → CPS.Send CPS.JVar (CPS.Var v) CPS.MVar)) j)
        m
    ⟶⟨ correctJ q m CPS.REtaLet ⟩
      cpskP q j m
    ∎
    where open CPS.Reasoning
  correctP {q = p'} (DSK.RAssoc {p} {q} {r}) j m =
    begin
      cpskP (DSK.Let (DSK.Let p q) r) j m
    ≡⟨ refl ⟩
      cpskP p
        (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar))
         (CPS.JCons (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar)) j))
        m
    ⟶⟨ correctJ p m CPS.RAssoc ⟩
      cpskP p
        (CPS.JCons
         (CPS.composeK (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar))
          (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar)))
         j)
        m
    ≡⟨ refl ⟩
      cpskP p
        (CPS.JCons k j)
        m
    ≡⟨ cong (λ k → cpskP p (CPS.JCons k j) m) k'≡k ⟩
      cpskP p
        (CPS.JCons k' j)
        m
    ≡⟨ refl ⟩
      cpskP (DSK.Let p (λ x → DSK.Let (q x) r)) j m
    ∎
    where 
      open CPS.Reasoning
      k = CPS.KFun
        (λ x →
           CPS.JMSubst (cpskP (q x) CPS.JVar CPS.MVar)
           (CPS.JCons (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
            CPS.JVar)
           CPS.MVar)
      k' = CPS.KFun (λ v → cpskP (DSK.Let (q v) r) CPS.JVar CPS.MVar)
      k'≡k = cong CPS.KFun (extensionality λ x → 
                  cps-JMsubst (q x) (CPS.JCons (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar)) CPS.JVar) CPS.MVar)
  correctP (DSK.RDelta+ {n₁} {n₂}) j m =
    begin
      cpskP (DSK.Add (DSK.Num n₁) (DSK.Num n₂)) j m
    ≡⟨ refl ⟩
      CPS.Add j (CPS.Num n₁) (CPS.Num n₂) m
    ⟶⟨ CPS.RDelta+ ⟩
      CPS.Send j (CPS.Num (n₁ + n₂)) m
    ≡⟨ refl ⟩
      cpskP (DSK.Return (DSK.Num (n₁ + n₂))) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RReturn {v} {v'} x) j m =
    begin
      cpskP (DSK.Return v) j m
    ≡⟨ refl ⟩
      CPS.Send j (cpskV v) m
    ⟶⟨ CPS.RSendV (correctV x) ⟩
      CPS.Send j (cpskV v') m
    ≡⟨ refl ⟩
      cpskP (DSK.Return v') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RApp₁ {v} {v'} {w} x) j m =
    begin
      cpskP (DSK.App v w) j m
    ≡⟨ refl ⟩
      CPS.App (cpskV v) (cpskV w) j m
    ⟶⟨ CPS.RAppV (correctV x) ⟩
      CPS.App (cpskV v') (cpskV w) j m
    ≡⟨ refl ⟩
      cpskP (DSK.App v' w) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RApp₂ {v} {w} {w'} x) j m =
    begin
      cpskP (DSK.App v w) j m
    ≡⟨ refl ⟩
      CPS.App (cpskV v) (cpskV w) j m
    ⟶⟨ CPS.RAppW (correctV x) ⟩
      CPS.App (cpskV v) (cpskV w') j m
    ≡⟨ refl ⟩
      cpskP (DSK.App v w') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RAdd₁ {v} {v'} {w} x) j m =
    begin
      cpskP (DSK.Add v w) j m
    ≡⟨ refl ⟩
      CPS.Add j (cpskV v) (cpskV w) m
    ⟶⟨ CPS.RAddV (correctV x) ⟩
      CPS.Add j (cpskV v') (cpskV w) m
    ≡⟨ refl ⟩
      cpskP (DSK.Add v' w) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RAdd₂ {v} {w} {w'} x) j m =
    begin
      cpskP (DSK.Add v w) j m
    ≡⟨ refl ⟩
      CPS.Add j (cpskV v) (cpskV w) m
    ⟶⟨ CPS.RAddW (correctV x) ⟩
      CPS.Add j (cpskV v) (cpskV w') m
    ≡⟨ refl ⟩
      cpskP (DSK.Add v w') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RLet₁ {p} {p'} {q} x) j m =
    begin
      cpskP (DSK.Let p q) j m
    ≡⟨ refl ⟩
      cpskP p
        (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) m
    ⟶⟨ correctP x (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) m ⟩
      cpskP p'
        (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) m
    ≡⟨ refl ⟩
      cpskP (DSK.Let p' q) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RLet₂ {p} {q} {q'} x) j m =
    begin
      cpskP (DSK.Let p q) j m
    ≡⟨ refl ⟩
      cpskP p
        (CPS.JCons (CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)) j) m
    ⟶⟨ correctJ p m (CPS.RJConsK (correctK x)) ⟩
      cpskP p
        (CPS.JCons (CPS.KFun (λ x₁ → cpskP (q' x₁) CPS.JVar CPS.MVar)) j) m
    ≡⟨ refl ⟩
      cpskP (DSK.Let p q') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.ROp {v} {v'} x) j m = 
    begin
      cpskP (DSK.Op v) j m
    ≡⟨ refl ⟩
      CPS.Op m (cpskV v) j
    ⟶⟨ CPS.ROpV (correctV x) ⟩
      CPS.Op m (cpskV v') j
    ≡⟨ refl ⟩
      cpskP (DSK.Op v') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RHandle₁ {d} {p} {p'} {r} {q} x) j m =
    begin
      cpskP (DSK.Handle d p r q) j m
    ≡⟨ refl ⟩
      cpskP p CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m)
    ⟶⟨ correctP x CPS.JNil (CPS.MCons j (cpskDepth d)
       (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
       (CPS.HFun (λ v r₁ → cpskP (q v r₁) CPS.JVar CPS.MVar)) m) ⟩
      cpskP p' CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m)
    ≡⟨ refl ⟩
      cpskP (DSK.Handle d p' r q) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RHandle₂ {d} {p} {r} {r'} {q} x) j m =
    begin
      cpskP (DSK.Handle d p r q) j m
    ≡⟨ refl ⟩
      cpskP p CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m)
    ⟶⟨ correctM p CPS.JNil (CPS.RMConsK (correctK x)) ⟩
      cpskP p CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r' v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m)
    ≡⟨ refl ⟩
      cpskP (DSK.Handle d p r' q) j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RHandle₃ {d} {p} {r} {q} {q'} x) j m = 
    begin
      cpskP (DSK.Handle d p r q) j m
    ≡⟨ refl ⟩
      cpskP p CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m)
    ⟶⟨ correctM p CPS.JNil (CPS.RMConsH (correctH x)) ⟩
      cpskP p CPS.JNil
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (q' v r) CPS.JVar CPS.MVar)) m)
    ≡⟨ refl ⟩
      cpskP (DSK.Handle d p r q') j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RHandleRet {v} {d} {Qret} {Qret'} {Qop} sub) j m =
    begin
      cpskP (DSK.Handle d (DSK.Return v) Qret Qop) j m
    ≡⟨ refl ⟩
      CPS.Send CPS.JNil (cpskV v)
        (CPS.MCons j (cpskDepth d)
         (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) m)
    ⟶⟨ CPS.RHandleRet (cps-subst sub CPS.sJVar CPS.sMVar) ⟩
      CPS.JMSubst (cpskP Qret' CPS.JVar CPS.MVar) j m
    ≡⟨ cps-JMsubst Qret' j m ⟩
      cpskP Qret' j m
    ∎
    where open CPS.Reasoning
  correctP (DSK.RHandleOpD {Qret} {Qop} {f} {v} {Qop'} sub) j m =
    begin
      cpskP (DSK.Handle DSK.deep (DSK.plug f (DSK.Op v)) Qret Qop) j m
    ≡⟨ refl ⟩
      cpskP (DSK.plug f (DSK.Op v)) CPS.JNil
        (CPS.MCons j CPS.deep
         (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) m)
    ≡⟨ cpskF-plug f (DSK.Op v) CPS.JNil (CPS.MCons j CPS.deep
       (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
       (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) m) ⟩
      CPS.Op
        (CPS.MCons j CPS.deep
         (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) m)
        (cpskV v) (cpskF f CPS.JNil)
    ⟶⟨ CPS.RHandleOpD 
          {v = cpskV v} {jc = cpskF f CPS.JNil} {j₀ = j} {k = CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar)} 
          {m₀ = m} {p = λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar} {p' = cpskP Qop' CPS.JVar CPS.MVar}
          (cps-subst2-opD sub)⟩
      CPS.JMSubst (cpskP Qop' CPS.JVar CPS.MVar) j m
    ≡⟨ cps-JMsubst Qop' j m ⟩
      cpskP Qop' j m
    ∎
    where 
    open CPS.Reasoning
  
    -- λy. handleD F[return y] with {x → Qret; x, k → Qop}
    res₁ = (DSK.Fun (λ y →
            DSK.Handle DSK.deep (DSK.plug f (DSK.Return (DSK.Var y))) Qret Qop))
    -- λy. λj. λm. (F : ()) y (<j, D, Qret†, H†> :: m)
    res₂ = (CPS.Fun
              (λ y →
                 CPS.Send (cpskF f CPS.JNil) (CPS.Var y)
                 (CPS.MCons CPS.JVar CPS.deep
                  (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
                  (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) CPS.MVar)))
    res-eq : (cpskV res₁) ≡ res₂ 
    res-eq = cong CPS.Fun (extensionality λ x → 
                cpskF-plug f (DSK.Return (DSK.Var x)) CPS.JNil (CPS.MCons CPS.JVar (cpskDepth DSK.deep)
                   (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
                   (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) CPS.MVar))

    cps-subst2-opD  : DSK.Subst2 
                         Qop 
                         v res₁
                         Qop' 
                    → CPS.VSubst2 
                         (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar) 
                         (cpskV v) res₂
                         (cpskP Qop' CPS.JVar CPS.MVar)
    cps-subst2-opD sub = subst 
        (λ r → CPS.VSubst2 
                         (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar) 
                         (cpskV v) r
                         (cpskP Qop' CPS.JVar CPS.MVar)) 
        res-eq 
        (cps-subst2 sub)
  correctP (DSK.RHandleOpS {Qret} {Qop} {f} {v} {Qop'} sub) j m =
    let open CPS.Reasoning in
    begin
      cpskP (DSK.Handle DSK.shallow (DSK.plug f (DSK.Op v)) Qret Qop) j m
    ≡⟨ refl ⟩
      cpskP (DSK.plug f (DSK.Op v)) CPS.JNil
        (CPS.MCons j CPS.shallow
         (CPS.KFun (λ v → cpskP (Qret v) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v r → cpskP (Qop v r) CPS.JVar CPS.MVar)) m)
    ≡⟨ cpskF-plug f (DSK.Op v) CPS.JNil (CPS.MCons j CPS.shallow
       (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
       (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) m) ⟩
      cpskP (DSK.Op v) (cpskF f CPS.JNil)
        (CPS.MCons j CPS.shallow
         (CPS.KFun (λ v₁ → cpskP (Qret v₁) CPS.JVar CPS.MVar))
         (CPS.HFun (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar)) m)
    ⟶⟨ CPS.RHandleOpS (cps-subst2-opS sub) ⟩
      CPS.JMSubst (cpskP Qop' CPS.JVar CPS.MVar) j m
    ≡⟨ cps-JMsubst Qop' j m ⟩
      cpskP Qop' j m
    ∎
    where

    -- λy. handle F[return y] with {x → Qret; x, k → Qop}
    res₁ = DSK.Fun (λ y → DSK.plug f (DSK.Return (DSK.Var y)))
    -- λy. λj. λm. ((F : ()) >> j) y m
    res₂ = CPS.Fun (λ y → CPS.Send (CPS.openJ (cpskF f CPS.JNil)) (CPS.Var y) CPS.MVar)

    res-eq : (cpskV res₁) ≡ res₂ 
    res-eq = cong CPS.Fun (extensionality λ x → 
              begin
                cpskP (DSK.plug f (DSK.Return (DSK.Var x))) CPS.JVar CPS.MVar
              ≡⟨ cpskF-plug f (DSK.Return (DSK.Var x)) CPS.JVar CPS.MVar ⟩
                CPS.Send (cpskF f CPS.JVar) (CPS.Var x) CPS.MVar
              ≡⟨ cong (λ z → CPS.Send z (CPS.Var x) CPS.MVar) (cpskF-open f) ⟩
                CPS.Send (CPS.openJ (cpskF f CPS.JNil)) (CPS.Var x) CPS.MVar
              ∎)
              where open ≡-Reasoning

    cps-subst2-opS  : DSK.Subst2 
                        Qop 
                        v 
                        res₁
                        Qop' 
                    → CPS.VSubst2 
                        (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar) 
                        (cpskV v)
                        res₂
                        (cpskP Qop' CPS.JVar CPS.MVar)
    cps-subst2-opS sub = 
      subst 
        (λ r →  CPS.VSubst2 
                        (λ v₁ r → cpskP (Qop v₁ r) CPS.JVar CPS.MVar) 
                        (cpskV v)
                        r
                        (cpskP Qop' CPS.JVar CPS.MVar))
        res-eq
        (cps-subst2 sub)

  correctP DSK.RId j m = CPS.RId
  correctP (DSK.RTrans p q r p₁ p₂) j m = CPS.RTrans (cpskP p j m) (cpskP q j m) (cpskP r j m) (correctP p₁ j m) (correctP p₂ j m)

soundness : {var : Set}
          → {p q : DSK.comp[ var ]}
          → {μ   : CPS.Mode}
          → (red : DSK.Reduce p q) 
          → CPS.Reduce (cpsk p) (cpsk q)
soundness red = correctP red CPS.JVar CPS.MVar
