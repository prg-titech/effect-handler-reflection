module DS-DSK.Soundness where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality
-- open ≡-Reasoning

open import Data.Empty using (⊥; ⊥-elim)

import DS 
import DSK 
open import DS-DSK
open import DSK-DS
open import Extensionality


-- (F[M])▷ = F▷▷[M▷]
kn-plug : {var : Set}
        → (f : DS.PCtx[ var ])
        → (m : DS.term[ var ])
        → kn (DS.plug f m)
        ≡ DSK.plug (knF f) (kn m)

kn-plug DS.FHole m = refl
kn-plug (DS.FLet f n) m = kn-plug f (DS.NonVal (DS.Let m n))

-- Values are never reduced to nonvalues
val-not-nonval  : {var : Set} 
                → {v : DS.value[ var ]} 
                → {p : DS.nonvalue[ var ]}
                → DS.Reduce (DS.Val v) (DS.NonVal p) 
                → ⊥
val-not-nonval (DS.RTrans m₁ (DS.Val v) m₃ r r₁) = val-not-nonval r₁
val-not-nonval (DS.RTrans m₁ (DS.NonVal p) m₃ r r₁) = val-not-nonval r

-- substitution lemmas
interleaved mutual
  -- M[V/x] = M' implies (M▷)[V▶/x] = M'▷
  kn-subst   : {var : Set}
              → {m   : var → DS.term[ var ]}
              → {m'  : DS.term[ var ]}
              → {v   : DS.value[ var ]}
              → (sub : DS.Subst m v m')
              → DSK.Subst (λ x → kn (m x)) (knV v) (kn m')
  -- V[W/x] = V' implies (V▶)[W▶/x] = V'▶
  kn-substV  : {var  : Set}
              → {v    : var → DS.value[ var ]}
              → {v' w : DS.value[ var ]}
              → (sub  : DS.SubstV v w v')
              → DSK.SubstV (λ x → knV (v x)) (knV w) (knV v')
  -- P[V/x] = P' implies (P▷)[V▶/x] = P'▷
  kn-substNV : {var : Set}
              → {p   : var → DS.nonvalue[ var ]}
              → {p'  : DS.nonvalue[ var ]}
              → {v   : DS.value[ var ]}
              → (sub : DS.SubstNV p v p')
              → DSK.Subst (λ x → knNV (p x)) (knV v) (knNV p')

  kn-subst (DS.sVal v) = DSK.sReturn (kn-substV v)
  kn-subst (DS.sNonVal p) = kn-substNV p

  kn-substV (DS.sVar= v) = DSK.sVar=
  kn-substV DS.sVar≠ = DSK.sVar≠
  kn-substV DS.sNum = DSK.sNum
  kn-substV (DS.sFun f) = DSK.sFun λ x → kn-subst (f x)

  kn-substNV (DS.sApp (DS.sVal v) (DS.sVal w)) = DSK.sApp (kn-substV v) (kn-substV w)
  kn-substNV (DS.sApp (DS.sVal v) (DS.sNonVal q)) = DSK.sLet (kn-substNV q) λ x → DSK.sApp (kn-substV v) DSK.sVar≠
  kn-substNV (DS.sApp (DS.sNonVal p) (DS.sVal w)) = DSK.sLet (kn-substNV p) λ x → DSK.sApp DSK.sVar≠ (kn-substV w)
  kn-substNV (DS.sApp (DS.sNonVal p) (DS.sNonVal q)) = 
    DSK.sLet (kn-substNV p) (λ x →
       DSK.sLet (kn-substNV q) (λ y → DSK.sApp DSK.sVar≠ DSK.sVar≠))
  kn-substNV (DS.sAdd (DS.sVal v) (DS.sVal w)) = DSK.sAdd (kn-substV v) (kn-substV w)
  kn-substNV (DS.sAdd (DS.sVal v) (DS.sNonVal q)) = DSK.sLet (kn-substNV q) λ x → DSK.sAdd (kn-substV v) DSK.sVar≠
  kn-substNV (DS.sAdd (DS.sNonVal p) (DS.sVal w)) = DSK.sLet (kn-substNV p) λ x → DSK.sAdd DSK.sVar≠ (kn-substV w)
  kn-substNV (DS.sAdd (DS.sNonVal p) (DS.sNonVal q)) = 
    DSK.sLet (kn-substNV p) (λ x →
         DSK.sLet (kn-substNV q) (λ y → DSK.sAdd DSK.sVar≠ DSK.sVar≠))
  kn-substNV (DS.sLet p q) = DSK.sLet (kn-subst p) λ x → kn-subst (q x)
  kn-substNV (DS.sHandle p q r) = DSK.sHandle (kn-subst p) (λ x → kn-subst (q x)) λ x k → kn-subst (r x k)
  kn-substNV (DS.sOp (DS.sVal v)) = DSK.sOp (kn-substV v)
  kn-substNV (DS.sOp (DS.sNonVal p)) = DSK.sLet (kn-substNV p) (λ x → DSK.sOp DSK.sVar≠)

kn-subst2  : {var : Set}
            → {m   : var → var → DS.term[ var ]}
            → {m'  : DS.term[ var ]}
            → {v w : DS.value[ var ]}
            → (sub : DS.Subst2 m v w m')
            → DSK.Subst2 (λ x k → kn (m x k)) (knV v) (knV w) (kn m')
kn-subst2 (DS.sSubst2 sub1 sub2) = DSK.sSubst2 (λ y → kn-subst (sub1 y)) (kn-subst sub2)

subst-constV  : {var : Set}
              → (w v : DSK.value[ var ])
              → DSK.SubstV (λ _ → w) v w
subst-constP  : {var : Set}
              → (p : DSK.comp[ var ])
              → (v : DSK.value[ var ])
              → DSK.Subst (λ _ → p) v p

subst-constV (DSK.Var x) w = DSK.sVar≠
subst-constV (DSK.Num n) w = DSK.sNum
subst-constV (DSK.Fun f) w = DSK.sFun λ x → subst-constP (f x) w
subst-constP (DSK.Return v) w = DSK.sReturn (subst-constV v w)
subst-constP (DSK.App v₁ v₂) w = DSK.sApp (subst-constV v₁ w) (subst-constV v₂ w)
subst-constP (DSK.Add v₁ v₂) w = DSK.sAdd (subst-constV v₁ w) (subst-constV v₂ w)
subst-constP (DSK.Let p q) w = DSK.sLet (subst-constP p w) λ x → subst-constP (q x) w
subst-constP (DSK.Handle d p Qret Qop) w = DSK.sHandle (subst-constP p w) (λ x → subst-constP (Qret x) w) λ x k → subst-constP (Qop x k) w
subst-constP (DSK.Op v) w = DSK.sOp (subst-constV v w)

interleaved mutual
  -- M →* M' implies M▷ →* M'▷
  correctM    : {var : Set}
              → {m n : DS.term[ var ]}
              → DS.Reduce m n
              → DSK.Reduce (kn m) (kn n)
  -- V →v* V' implies V▶ →v* V'▶
  correctV    : {var : Set}
              → {v w : DS.value[ var ]}
              → DS.ReduceV v w
              → DSK.ReduceV (knV v) (knV w)
  -- V →* W implies V▶ →v* W▶ 
  correctVal  : {var : Set}
              → {v w : DS.value[ var ]}
              → DS.Reduce (DS.Val v) (DS.Val w)
              → DSK.ReduceV (knV v) (knV w)
  -- P →* M implies P▷ →* M▷
  correctNV : {var : Set}
            → {p : DS.nonvalue[ var ]}
            → {m : DS.term[ var ]}
            → DS.ReduceNV p m
            → DSK.Reduce (knNV p) (kn m)

  correctM (DS.RVal red) = DSK.RReturn (correctV red)
  correctM (DS.RNonVal red) = correctNV red
  correctM DS.RId = DSK.RId
  correctM (DS.RTrans m₁ m₂ m₃ red red₁) = DSK.RTrans (kn m₁) (kn m₂) (kn m₃) (correctM red) (correctM red₁)

  correctV DS.REtaV = DSK.REtaV
  correctV (DS.RFun x) = DSK.RFun λ v → correctM (x v)
  correctV DS.RId = DSK.RId
  correctV (DS.RTrans v₁ v₂ v₃ red red₁) = DSK.RTrans (knV v₁) (knV v₂) (knV v₃) (correctV red) (correctV red₁)

  correctNV (DS.RBetaV sub) = DSK.RBetaV (kn-subst sub)
  correctNV DS.REtaLet = DSK.REtaLet
  correctNV (DS.RBetaLet sub) = DSK.RBetaLet (kn-subst sub)
  correctNV DS.RDelta+ = DSK.RDelta+
  correctNV DS.RAssoc = DSK.RAssoc
  correctNV (DS.RLetApp1 {p} {m = DS.Val v}) = DSK.RId
  correctNV (DS.RLetApp1 {p} {m = DS.NonVal q}) = DSK.RId
  correctNV DS.RLetApp2 = DSK.RId
  correctNV (DS.RLetAdd1 {p} {m = DS.Val v}) = DSK.RId
  correctNV (DS.RLetAdd1 {p} {m = DS.NonVal p₁}) = DSK.RId
  correctNV DS.RLetAdd2 = DSK.RId
  correctNV DS.RLetOp = DSK.RId
  correctNV (DS.RHandleRet sub) = DSK.RHandleRet (kn-subst sub)
  correctNV {m = m} (DS.RHandleOpS {f} {v = v} {Mret = Mret} {Mop = Mop} sub) =
    begin
      knNV
        (DS.Handle DS.shallow (DS.plug f (DS.NonVal (DS.Op (DS.Val v))))
         Mret Mop)
    ≡⟨ refl ⟩
      DSK.Handle DSK.shallow
        (kn (DS.plug f (DS.NonVal (DS.Op (DS.Val v))))) (λ x → kn (Mret x))
        (λ x k → kn (Mop x k))
    ≡⟨ cong (λ p → DSK.Handle DSK.shallow p (λ x → kn (Mret x)) (λ x k → kn (Mop x k))) 
        (kn-plug f (DS.NonVal (DS.Op (DS.Val v)))) ⟩
      DSK.Handle DSK.shallow (DSK.plug (knF f) (DSK.Op (knV v)))
        (λ x → kn (Mret x)) (λ x k → kn (Mop x k))
    ⟶⟨ DSK.RHandleOpS {f = knF f} (kn-subst2-opS sub) ⟩
      kn m
    ∎
    where 
    open DSK.Reasoning
    res₁ = DS.Fun (λ y → DS.plug f (DS.Val (DS.Var y)))
    res₂ = DSK.Fun λ y → DSK.plug (knF f) (DSK.Return (DSK.Var y))
    res-eq : knV res₁ ≡ res₂
    res-eq = cong DSK.Fun (extensionality λ x → 
              kn-plug f (DS.Val (DS.Var x)))

    kn-subst2-opS  : DS.Subst2 Mop v res₁ m 
                    → DSK.Subst2 (λ x k → kn (Mop x k)) (knV v) res₂ (kn m)
    kn-subst2-opS sub = 
      subst 
        (λ r → DSK.Subst2 (λ x k → kn (Mop x k)) (knV v) r (kn m)) res-eq (kn-subst2 sub)
  correctNV {m = m} (DS.RHandleOpD {f} {v = v} {Mret = Mret} {Mop = Mop} sub) =
    begin
      knNV
        (DS.Handle DS.deep (DS.plug f (DS.NonVal (DS.Op (DS.Val v)))) Mret
         Mop)
    ≡⟨ refl ⟩
      DSK.Handle DSK.deep (kn (DS.plug f (DS.NonVal (DS.Op (DS.Val v)))))
        (λ x → kn (Mret x)) (λ x k → kn (Mop x k))
    ≡⟨ cong (λ p → DSK.Handle DSK.deep p (λ x → kn (Mret x)) (λ x k → kn (Mop x k))) 
        (kn-plug f (DS.NonVal (DS.Op (DS.Val v)))) ⟩
      DSK.Handle DSK.deep (DSK.plug (knF f) (DSK.Op (knV v)))
        (λ x → kn (Mret x)) (λ x k → kn (Mop x k))
    ⟶⟨ DSK.RHandleOpD {f = knF f} (kn-subst2-opD sub) ⟩
      kn m
    ∎
    where 
    open DSK.Reasoning
    res₁ = DS.Fun (λ y → DS.NonVal
            (DS.Handle DS.deep (DS.plug f (DS.Val (DS.Var y))) Mret Mop))
    res₂ = DSK.Fun (λ y →
            DSK.Handle DSK.deep (DSK.plug (knF f) (DSK.Return (DSK.Var y)))
         (λ x → kn (Mret x)) (λ x k → kn (Mop x k)))
    res-eq : knV res₁ ≡ res₂
    res-eq = cong DSK.Fun (extensionality λ x → 
              cong (λ p → (DSK.Handle DSK.deep p (λ x₁ → kn (Mret x₁)) (λ x₁ k → kn (Mop x₁ k)))) (kn-plug f (DS.Val (DS.Var x))))

    kn-subst2-opD : DS.Subst2 Mop v res₁ m 
                  → DSK.Subst2 (λ x k → kn (Mop x k)) (knV v) res₂ (kn m)
    kn-subst2-opD sub = 
      subst 
        (λ r → DSK.Subst2 (λ x k → kn (Mop x k)) (knV v) r (kn m))
        res-eq 
        (kn-subst2 sub)
    
  correctNV (DS.RApp₁ {DS.Val v} {DS.Val v'} {n = DS.Val w} red) = DSK.RApp₁ (correctVal red)
  correctNV (DS.RApp₁ {DS.Val v} {DS.Val v₁} {n = DS.NonVal p} red) = DSK.RLet₂ λ x → DSK.RApp₁ (correctVal red)
  correctNV (DS.RApp₁ {DS.Val v} {DS.NonVal p} {n = DS.Val w} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RApp₁ {DS.Val v} {DS.NonVal p} {n = DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RApp₁ {DS.NonVal p} {DS.Val v} {n = DS.Val w} red) = 
    begin
      knNV (DS.App (DS.NonVal p) (DS.Val w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p) (λ x → DSK.App (DSK.Var x) (knV w))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val v)) (λ x → DSK.App (DSK.Var x) (knV w))
    ⟶⟨ DSK.RBetaLet (DSK.sApp DSK.sVar= (subst-constV (knV w) (knV v))) ⟩
      DSK.App (knV v) (knV w)
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.App (DS.Val v) (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RApp₁ {DS.NonVal p} {DS.Val v} {n = DS.NonVal q} red) = 
    begin
      knNV (DS.App (DS.NonVal p) (DS.NonVal q))
    ≡⟨ refl ⟩
      DSK.Let (knNV p)
        (λ x → DSK.Let (knNV q) (λ y → DSK.App (DSK.Var x) (DSK.Var y)))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (DSK.Return (knV v))
        (λ x → DSK.Let (knNV q) (λ y → DSK.App (DSK.Var x) (DSK.Var y)))
    ⟶⟨ DSK.RBetaLet (DSK.sLet (subst-constP (knNV q) (knV v)) λ x → DSK.sApp DSK.sVar= DSK.sVar≠) ⟩
      DSK.Let (knNV q) (λ z → DSK.App (knV v) (DSK.Var z))
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.App (DS.Val v) (DS.NonVal q)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RApp₁ {DS.NonVal p} {DS.NonVal p'} {n = DS.Val w} red) =
    begin
      knNV (DS.App (DS.NonVal p) (DS.Val w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p) (λ x → DSK.App (DSK.Var x) (knV w))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.NonVal p')) (λ x → DSK.App (DSK.Var x) (knV w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p') (λ x → DSK.App (DSK.Var x) (knV w))
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.App (DS.NonVal p') (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RApp₁ {DS.NonVal p} {DS.NonVal p'} {n = DS.NonVal q} red) = 
    DSK.RLet₁(correctNV (DS.RTrans p (DS.NonVal p) (DS.NonVal p') DS.RId red))
  correctNV (DS.RApp₂ {DS.Val v} {n = DS.Val w} {DS.Val w'} red) = DSK.RApp₂ (correctVal red)
  correctNV (DS.RApp₂ {DS.Val v} {n = DS.Val w} {DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RApp₂ {DS.Val v} {n = DS.NonVal q} {DS.Val w} red) = 
    begin
      knNV (DS.App (DS.Val v) (DS.NonVal q))
    ≡⟨ refl ⟩
      DSK.Let (knNV q) (λ y → DSK.App (knV v) (DSK.Var y))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (DSK.Return (knV w)) (λ y → DSK.App (knV v) (DSK.Var y))
    ⟶⟨ DSK.RBetaLet (DSK.sApp (subst-constV (knV v) (knV w)) DSK.sVar=) ⟩ 
      DSK.App (knV v) (knV w)
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.App (DS.Val v) (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RApp₂ {DS.Val v} {n = DS.NonVal q} {DS.NonVal q'} red) = DSK.RLet₁ (correctNV (DS.RTrans q (DS.NonVal q) (DS.NonVal q') DS.RId red))
  correctNV (DS.RApp₂ {DS.NonVal p} {n = DS.Val w} {DS.Val w'} red) = DSK.RLet₂ λ x → DSK.RApp₂ (correctVal red)
  correctNV (DS.RApp₂ {DS.NonVal p} {n = DS.Val w} {DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RApp₂ {DS.NonVal p} {n = DS.NonVal q} {DS.Val w} red) = DSK.RLet₂ λ x → 
    begin
      DSK.Let (knNV q) (λ y → DSK.App (DSK.Var x) (DSK.Var y))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val w)) (λ y → DSK.App (DSK.Var x) (DSK.Var y))
    ⟶⟨ DSK.RBetaLet (DSK.sApp DSK.sVar≠ DSK.sVar=) ⟩
      DSK.App (DSK.Var x) (knV w)
    ∎
    where open DSK.Reasoning
  correctNV (DS.RApp₂ {DS.NonVal p} {n = DS.NonVal q} {DS.NonVal q'} red) = 
    DSK.RLet₂ (λ x →
       DSK.RLet₁
       (correctNV (DS.RTrans q (DS.NonVal q) (DS.NonVal q') DS.RId red)))

  correctNV (DS.RAdd₁ {DS.Val v} {DS.Val v'} {n = DS.Val w} red) = DSK.RAdd₁ (correctVal red)
  correctNV (DS.RAdd₁ {DS.Val v} {DS.Val v₁} {n = DS.NonVal p} red) = DSK.RLet₂ λ x → DSK.RAdd₁ (correctVal red)
  correctNV (DS.RAdd₁ {DS.Val v} {DS.NonVal p} {n = DS.Val w} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RAdd₁ {DS.Val v} {DS.NonVal p} {n = DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RAdd₁ {DS.NonVal p} {DS.Val v} {n = DS.Val w} red) = 
    begin
      knNV (DS.Add (DS.NonVal p) (DS.Val w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p) (λ x → DSK.Add (DSK.Var x) (knV w))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val v)) (λ x → DSK.Add (DSK.Var x) (knV w))
    ⟶⟨ DSK.RBetaLet (DSK.sAdd DSK.sVar= (subst-constV (knV w) (knV v))) ⟩
      DSK.Add (knV v) (knV w)
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.Add (DS.Val v) (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RAdd₁ {DS.NonVal p} {DS.Val v} {n = DS.NonVal q} red) = 
    begin
      knNV (DS.Add (DS.NonVal p) (DS.NonVal q))
    ≡⟨ refl ⟩
      DSK.Let (knNV p)
        (λ x → DSK.Let (knNV q) (λ y → DSK.Add (DSK.Var x) (DSK.Var y)))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (DSK.Return (knV v))
        (λ x → DSK.Let (knNV q) (λ y → DSK.Add (DSK.Var x) (DSK.Var y)))
    ⟶⟨ DSK.RBetaLet (DSK.sLet (subst-constP (knNV q) (knV v)) λ x → DSK.sAdd DSK.sVar= DSK.sVar≠) ⟩
      DSK.Let (knNV q) (λ z → DSK.Add (knV v) (DSK.Var z))
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.Add (DS.Val v) (DS.NonVal q)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RAdd₁ {DS.NonVal p} {DS.NonVal p'} {n = DS.Val w} red) =
    begin
      knNV (DS.Add (DS.NonVal p) (DS.Val w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p) (λ x → DSK.Add (DSK.Var x) (knV w))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.NonVal p')) (λ x → DSK.Add (DSK.Var x) (knV w))
    ≡⟨ refl ⟩
      DSK.Let (knNV p') (λ x → DSK.Add (DSK.Var x) (knV w))
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.Add (DS.NonVal p') (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RAdd₁ {DS.NonVal p} {DS.NonVal p'} {n = DS.NonVal q} red) = 
    DSK.RLet₁(correctNV (DS.RTrans p (DS.NonVal p) (DS.NonVal p') DS.RId red))
  correctNV (DS.RAdd₂ {DS.Val v} {n = DS.Val w} {DS.Val w'} red) = DSK.RAdd₂ (correctVal red)
  correctNV (DS.RAdd₂ {DS.Val v} {n = DS.Val w} {DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RAdd₂ {DS.Val v} {n = DS.NonVal q} {DS.Val w} red) = 
    begin
      knNV (DS.Add (DS.Val v) (DS.NonVal q))
    ≡⟨ refl ⟩
      DSK.Let (knNV q) (λ y → DSK.Add (knV v) (DSK.Var y))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val w)) (λ y → DSK.Add (knV v) (DSK.Var y))
    ⟶⟨ DSK.RBetaLet (DSK.sAdd (subst-constV (knV v) (knV w)) DSK.sVar=) ⟩
      DSK.Add (knV v) (knV w)
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.Add (DS.Val v) (DS.Val w)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.RAdd₂ {DS.Val v} {n = DS.NonVal q} {DS.NonVal q'} red) = DSK.RLet₁ (correctNV (DS.RTrans q (DS.NonVal q) (DS.NonVal q') DS.RId red))
  correctNV (DS.RAdd₂ {DS.NonVal p} {n = DS.Val w} {DS.Val w'} red) = DSK.RLet₂ λ x → DSK.RAdd₂ (correctVal red)
  correctNV (DS.RAdd₂ {DS.NonVal p} {n = DS.Val w} {DS.NonVal q} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RAdd₂ {DS.NonVal p} {n = DS.NonVal q} {DS.Val w} red) = DSK.RLet₂ λ x →
    begin
      DSK.Let (knNV q) (λ y → DSK.Add (DSK.Var x) (DSK.Var y))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val w)) (λ y → DSK.Add (DSK.Var x) (DSK.Var y))
    ⟶⟨ DSK.RBetaLet (DSK.sAdd DSK.sVar≠ DSK.sVar=) ⟩
      DSK.Add (DSK.Var x) (knV w)
    ∎
    where open DSK.Reasoning
  correctNV (DS.RAdd₂ {DS.NonVal p} {n = DS.NonVal q} {DS.NonVal q'} red) = 
    DSK.RLet₂ (λ x →
       DSK.RLet₁
       (correctNV (DS.RTrans q (DS.NonVal q) (DS.NonVal q') DS.RId red)))

  correctNV (DS.RLet₁ {DS.Val v} {m' = DS.Val v'} {n = n} red) = DSK.RLet₁ (DSK.RReturn (correctVal red))
  correctNV (DS.RLet₁ {DS.Val v} {m' = DS.NonVal p} {n = n} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RLet₁ {DS.NonVal p} {m' = DS.Val v} {n = n} red) = DSK.RLet₁ (correctM red)
  correctNV (DS.RLet₁ {DS.NonVal p} {m' = DS.NonVal p'} {n = n} red) = DSK.RLet₁ (correctNV (DS.RTrans p (DS.NonVal p) (DS.NonVal p') DS.RId red))
  correctNV (DS.RLet₂ red) = DSK.RLet₂ λ x → correctM (red x)
  correctNV (DS.RHandle₁ {m = DS.Val v} {DS.Val v'} red) = DSK.RHandle₁ (DSK.RReturn (correctVal red))
  correctNV (DS.RHandle₁ {m = DS.Val v} {DS.NonVal p} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.RHandle₁ {m = DS.NonVal p} {DS.Val v} red) = DSK.RHandle₁ (correctM red)
  correctNV (DS.RHandle₁ {m = DS.NonVal p} {DS.NonVal p'} red) = DSK.RHandle₁ (correctNV (DS.RTrans p (DS.NonVal p) (DS.NonVal p') DS.RId red))
  correctNV (DS.RHandle₂ red) = DSK.RHandle₂ λ x → correctM (red x)
  correctNV (DS.RHandle₃ red) = DSK.RHandle₃ λ x k → correctM (red x k)
  correctNV (DS.ROp {DS.Val v} {DS.Val v'} red) = DSK.ROp (correctVal red)
  correctNV (DS.ROp {DS.Val v} {DS.NonVal p} red) = ⊥-elim (val-not-nonval red)
  correctNV (DS.ROp {DS.NonVal p} {DS.Val v} red) = 
    begin
      knNV (DS.Op (DS.NonVal p))
    ≡⟨ refl ⟩
      DSK.Let (knNV p) (λ x → DSK.Op (DSK.Var x))
    ⟶⟨ DSK.RLet₁ (correctM red) ⟩
      DSK.Let (kn (DS.Val v)) (λ x → DSK.Op (DSK.Var x))
    ⟶⟨ DSK.RBetaLet (DSK.sOp DSK.sVar=) ⟩
      DSK.Op (knV v)
    ≡⟨ refl ⟩ 
      kn (DS.NonVal (DS.Op (DS.Val v)))
    ∎
    where open DSK.Reasoning
  correctNV (DS.ROp {DS.NonVal p} {DS.NonVal p'} red) = DSK.RLet₁ (correctM red)
  correctNV DS.RId = DSK.RId
  correctNV (DS.RTrans p (DS.Val v) (DS.Val v') red reds) = DSK.RTrans (knNV p) (kn (DS.Val v)) (kn (DS.Val v')) (correctNV red) (DSK.RReturn (correctVal reds))
  correctNV (DS.RTrans p (DS.Val q) (DS.NonVal w) red reds) = ⊥-elim (val-not-nonval reds)
  correctNV (DS.RTrans p (DS.NonVal q) m red reds) = DSK.RTrans (knNV p) (kn (DS.NonVal q)) (kn m) (correctNV red) (correctM reds)

  correctVal (DS.RVal DS.REtaV) = DSK.REtaV
  correctVal (DS.RVal (DS.RFun f)) = DSK.RFun λ x → correctM (f x)
  correctVal (DS.RVal DS.RId) = DSK.RId
  correctVal (DS.RVal (DS.RTrans v₁ v₂ v₃ red reds)) = DSK.RTrans (knV v₁) (knV v₂) (knV v₃) (correctV red) (correctV reds)
  correctVal DS.RId = DSK.RId
  correctVal {v = v} {w} (DS.RTrans m₁ (DS.Val v') m₃ red reds) = DSK.RTrans (knV v) (knV v') (knV w) (correctVal red) (correctVal reds)
  correctVal {v = v} {w} (DS.RTrans m₁ (DS.NonVal p) m₃ red reds) = ⊥-elim (val-not-nonval red)
