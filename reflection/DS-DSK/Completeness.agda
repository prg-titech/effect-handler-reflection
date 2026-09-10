module DS-DSK.Completeness where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality
-- open ≡-Reasoning

import DS 
import DSK 
open import DS-DSK
open import DSK-DS
open import Extensionality

-- (F[P])◁ ≡ F◁◁[P◁]
emb-plug : {var : Set}
         → (f : DSK.PCtx[ var ])
         → (p : DSK.comp[ var ])
         → embP (DSK.plug f p)
         ≡ DS.plug (embF f) (embP p)
emb-plug DSK.FHole p = refl
emb-plug (DSK.FLet f q) p = emb-plug f (DSK.Let p q)

-- Substitution lemmas
interleaved mutual
  -- P[V/x] = P' implies (P◁)[V◀/x] = P'◁
  emb-subst  : {var : Set}
            → {p  : var → DSK.comp[ var ]}
            → {p' : DSK.comp[ var ]}
            → {v  : DSK.value[ var ]}
            → (sub : DSK.Subst p v p')
            → DS.Subst (λ x → embP (p x)) (embV v) (embP p')
  -- V[W/x] = V' implies (V◀)[W◀/x] = V'◀ 
  emb-substV : {var : Set}
            → {v  : var → DSK.value[ var ]}
            → {v' : DSK.value[ var ]}
            → {w  : DSK.value[ var ]}
            → (sub : DSK.SubstV v w v')
            → DS.SubstV (λ x → embV (v x)) (embV w) (embV v')
  
  emb-subst (DSK.sReturn sub) = DS.sVal (emb-substV sub)
  emb-subst (DSK.sApp subv subw) = DS.sNonVal (DS.sApp (DS.sVal (emb-substV subv)) (DS.sVal (emb-substV subw)))
  emb-subst (DSK.sAdd subv subw) = DS.sNonVal (DS.sAdd (DS.sVal (emb-substV subv)) (DS.sVal (emb-substV subw)))
  emb-subst (DSK.sLet subp subq) = DS.sNonVal (DS.sLet (emb-subst subp) λ x → emb-subst (subq x))
  emb-subst (DSK.sHandle subp subqr subqo) = DS.sNonVal (DS.sHandle (emb-subst subp) (λ x → emb-subst (subqr x)) λ x k → emb-subst (subqo x k))
  emb-subst (DSK.sOp subv) = DS.sNonVal (DS.sOp (DS.sVal (emb-substV subv)))

  emb-substV DSK.sVar= = DS.sVar= (embV _)
  emb-substV DSK.sVar≠ = DS.sVar≠
  emb-substV DSK.sNum = DS.sNum
  emb-substV (DSK.sFun f) = DS.sFun λ v → emb-subst (f v)

emb-subst2 : {var : Set}
          → {p   : var → var → DSK.comp[ var ]}
          → {p'  : DSK.comp[ var ]}
          → {v w : DSK.value[ var ]}
          → (sub : DSK.Subst2 p v w p')
          → DS.Subst2 (λ x k → embP (p x k)) (embV v) (embV w) (embP p')
emb-subst2 (DSK.sSubst2 sub1 sub2) = DS.sSubst2 (λ x → emb-subst (sub1 x)) (emb-subst sub2)

interleaved mutual
  -- P →* Q implies P◁ →* Q◁
  correctP  : {var : Set}
            → {p q : DSK.comp[ var ]}
            → DSK.Reduce p q
            → DS.Reduce (embP p) (embP q)
  -- V →v* W implies V◀ →v* W◀ 
  correctV  : {var : Set}
            → {v w  : DSK.value[ var ]}
            → DSK.ReduceV v w 
            → DS.ReduceV (embV v) (embV w)

  correctV DSK.REtaV = DS.REtaV
  correctV (DSK.RFun f) = DS.RFun λ x → correctP (f x)
  correctV DSK.RId = DS.RId
  correctV (DSK.RTrans u v w red red₁) = DS.RTrans (embV u) (embV v) (embV w) (correctV red) (correctV red₁)

  correctP {q = q} (DSK.RBetaV {p} {v = v} sub) =
    begin
      embP (DSK.App (DSK.Fun p) v)
    ≡⟨ refl ⟩
      DS.NonVal
        (DS.App (DS.Val (DS.Fun (λ x → embP (p x)))) (DS.Val (embV v)))
    ⟶⟨ DS.RNonVal (DS.RBetaV (emb-subst sub)) ⟩
      embP q
    ∎
    where open DS.Reasoning
  correctP {q = q} (DSK.RBetaLet {p} {v = v} sub) =
    begin
      embP (DSK.Let (DSK.Return v) p)
    ≡⟨ refl ⟩
      DS.NonVal (DS.Let (DS.Val (embV v)) (λ x → embP (p x)))
    ⟶⟨ DS.RNonVal (DS.RBetaLet (emb-subst sub)) ⟩
      embP q
    ∎
    where open DS.Reasoning
  correctP {q = q} DSK.REtaLet =
    begin
      embP (DSK.Let q (λ x → DSK.Return (DSK.Var x)))
    ≡⟨ refl ⟩
      DS.NonVal (DS.Let (embP q) (λ x → DS.Val (DS.Var x)))
    ⟶⟨ DS.RNonVal DS.REtaLet ⟩
      embP q
    ∎
    where open DS.Reasoning
  correctP (DSK.RAssoc {p} {q} {r = r}) =
    begin
      embP (DSK.Let (DSK.Let p q) r)
    ≡⟨ refl ⟩
      DS.NonVal
        (DS.Let (DS.NonVal (DS.Let (embP p) (λ x → embP (q x))))
         (λ x → embP (r x)))
    ⟶⟨ DS.RNonVal DS.RAssoc ⟩
      DS.NonVal
        (DS.Let (embP p)
         (λ x → DS.NonVal (DS.Let (embP (q x)) (λ x₁ → embP (r x₁)))))
    ≡⟨ refl ⟩ 
      embP (DSK.Let p (λ x → DSK.Let (q x) r))
    ∎
    where open DS.Reasoning
  correctP (DSK.RDelta+ {n₁} {n₂}) =
    begin
      embP (DSK.Add (DSK.Num n₁) (DSK.Num n₂))
    ≡⟨ refl ⟩
      DS.NonVal (DS.Add (DS.Val (DS.Num n₁)) (DS.Val (DS.Num n₂)))
    ⟶⟨ DS.RNonVal DS.RDelta+ ⟩
      DS.Val (DS.Num (n₁ + n₂))
    ≡⟨ refl ⟩ 
      embP (DSK.Return (DSK.Num (n₁ + n₂)))
    ∎
    where open DS.Reasoning
  correctP {q = q} (DSK.RHandleRet {v} {d = d} {Qret = Qret} {Qop = Qop} sub) =
    begin
      embP (DSK.Handle d (DSK.Return v) Qret Qop)
    ≡⟨ refl ⟩
      DS.NonVal
        (DS.Handle (embDepth d) (DS.Val (embV v)) (λ x → embP (Qret x))
         (λ x k → embP (Qop x k)))
    ⟶⟨ DS.RNonVal (DS.RHandleRet (emb-subst sub)) ⟩
      embP q
    ∎
    where open DS.Reasoning
  correctP {q = q} (DSK.RHandleOpD {Qret} {Qop = Qop} {f = f} {v = v} sub) =
    begin
      embP (DSK.Handle DSK.deep (DSK.plug f (DSK.Op v)) Qret Qop)
    ≡⟨ refl ⟩
      DS.NonVal
        (DS.Handle DS.deep (embP (DSK.plug f (DSK.Op v)))
         (λ x → embP (Qret x)) (λ x k → embP (Qop x k)))
    ≡⟨ cong (λ p' → DS.NonVal (DS.Handle DS.deep p' (λ v₁ → embP (Qret v₁)) λ v₁ v₂ → embP (Qop v₁ v₂)))
        (emb-plug f (DSK.Op v)) ⟩
      DS.NonVal
        (DS.Handle DS.deep
         (DS.plug (embF f) (DS.NonVal (DS.Op (DS.Val (embV v)))))
         (λ v₁ → embP (Qret v₁)) (λ v₁ v₂ → embP (Qop v₁ v₂)))
    ⟶⟨ DS.RNonVal (DS.RHandleOpD {f = embF f} (emb-subst2-opD sub)) ⟩
      embP q
    ∎
    where
    open DS.Reasoning
    res₁ = DSK.Fun (λ y →
            DSK.Handle DSK.deep (DSK.plug f (DSK.Return (DSK.Var y))) Qret Qop)
    res₂ = DS.Fun
            (λ y →
              DS.NonVal
              (DS.Handle DS.deep (DS.plug (embF f) (DS.Val (DS.Var y)))
                (λ v₁ → embP (Qret v₁)) (λ v₁ v₂ → embP (Qop v₁ v₂))))
    res-eq : embV res₁ ≡ res₂
    res-eq = cong DS.Fun (extensionality λ x → 
              cong (λ p' → DS.NonVal (DS.Handle DS.deep p' (λ x₁ → embP (Qret x₁)) (λ x₁ k → embP (Qop x₁ k)))) (emb-plug f (DSK.Return (DSK.Var x))))
    
    emb-subst2-opD : DSK.Subst2 Qop v res₁ q 
                  → DS.Subst2 (λ x k → embP (Qop x k)) (embV v) res₂ (embP q)
    emb-subst2-opD sub = 
      subst 
        (λ r →  DS.Subst2 
                  (λ x k → embP (Qop x k))
                  (embV v)
                  r
                  (embP q)) 
        res-eq
        (emb-subst2 sub)
  correctP {q = q} (DSK.RHandleOpS {Qret} {Qop = Qop} {f = f} {v = v} sub) =
    begin
      embP (DSK.Handle DSK.shallow (DSK.plug f (DSK.Op v)) Qret Qop)
    ≡⟨ refl ⟩
      DS.NonVal
        (DS.Handle DS.shallow (embP (DSK.plug f (DSK.Op v)))
         (λ x → embP (Qret x)) (λ x k → embP (Qop x k)))
    ≡⟨ cong (λ p → DS.NonVal
             (DS.Handle DS.shallow p
               (λ x → embP (Qret x)) (λ x k → embP (Qop x k)))) 
        (emb-plug f (DSK.Op v)) ⟩ 
      DS.NonVal
        (DS.Handle DS.shallow (DS.plug (embF f) (embP (DSK.Op v)))
         (λ x → embP (Qret x)) (λ x k → embP (Qop x k)))
    ⟶⟨ DS.RNonVal (DS.RHandleOpS {f = embF f} (emb-subst2-opS sub)) ⟩
      embP q
    ∎
    where 
    open DS.Reasoning
    res₁ = DSK.Fun (λ y → DSK.plug f (DSK.Return (DSK.Var y)))
    res₂ = DS.Fun (λ y → DS.plug (embF f) (DS.Val (DS.Var y)))
    res-eq : embV res₁ ≡ res₂
    res-eq = cong DS.Fun (extensionality λ x → 
              emb-plug f (DSK.Return (DSK.Var x)))

    emb-subst2-opS : DSK.Subst2 Qop v res₁ q 
                  → DS.Subst2 (λ x k → embP (Qop x k)) (embV v) res₂ (embP q)
    emb-subst2-opS sub = subst 
      (λ r → DS.Subst2 (λ x k → embP (Qop x k)) (embV v) r (embP q)) 
      res-eq 
      (emb-subst2 sub)
  correctP (DSK.RReturn {v} {v'} sub) =
    begin
      embP (DSK.Return v)
    ≡⟨ refl ⟩
      DS.Val (embV v)
    ⟶⟨ DS.RVal (correctV sub) ⟩
      DS.Val (embV v')
    ≡⟨ refl ⟩ 
      embP (DSK.Return v')
    ∎
    where open DS.Reasoning
  correctP (DSK.RApp₁ {v} {v'} {w = w} red) = DS.RNonVal (DS.RApp₁ (DS.RVal (correctV red)))
  correctP (DSK.RApp₂ {v} {w} {w' = w'} red) = DS.RNonVal (DS.RApp₂ (DS.RVal (correctV red)))
  correctP (DSK.RAdd₁ {v} {v'} {w = w} red) = DS.RNonVal (DS.RAdd₁ (DS.RVal (correctV red)))
  correctP (DSK.RAdd₂ {v} {w} {w' = w'} red) = DS.RNonVal (DS.RAdd₂ (DS.RVal (correctV red)))
  correctP (DSK.RLet₁ {p} {p'} {q = q} red) = DS.RNonVal (DS.RLet₁ (correctP red))
  correctP (DSK.RLet₂ {p} {q} {q' = q'} red) = DS.RNonVal (DS.RLet₂ λ x → correctP (red x))
  correctP (DSK.RHandle₁ {d} {p} {p'} {r} {q = q} red) = DS.RNonVal (DS.RHandle₁ (correctP red))
  correctP (DSK.RHandle₂ {d} {p} {r} {r'} {q} red) = DS.RNonVal (DS.RHandle₂ λ x → correctP (red x))
  correctP (DSK.RHandle₃ {d} {p} {r} {q} {q'} red) = DS.RNonVal (DS.RHandle₃ λ x k → correctP (red x k))
  correctP (DSK.ROp {v} {v'} red) = DS.RNonVal (DS.ROp (DS.RVal (correctV red)))
  correctP DSK.RId = DS.RId
  correctP (DSK.RTrans p q r red reds) = DS.RTrans (embP p) (embP q) (embP r) (correctP red) (correctP reds)
