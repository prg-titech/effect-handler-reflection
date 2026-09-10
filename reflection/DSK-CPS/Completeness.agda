module DSK-CPS.Completeness where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality
-- open ≡-Reasoning

import DSK 
import CPS 
open import DSK-CPS
open import CPS-DSK
open import Extensionality
-- open CPS.Reasoning


-- P →* Q implies F[P] →* F[Q]
reduce-plugF  : {var : Set}
              → (f : DSK.PCtx[ var ])
              → {p q : DSK.comp[ var ]}
              → DSK.Reduce p q 
              → DSK.Reduce
                  (DSK.plug f p)
                  (DSK.plug f q)
-- P →* Q implies G[P] →* G[Q]
reduce-plugG  : {var : Set}
              → (g : DSK.MCtx[ var ])
              → {p q : DSK.comp[ var ]}
              → DSK.Reduce p q 
              → DSK.Reduce
                  (DSK.plugM g p)
                  (DSK.plugM g q)
-- P →* Q implies m♯♯[ j♭♭[P] ] →* m♯♯[ j♭♭[Q] ]
reduce-plug : {var : Set}
            → {μ : CPS.Mode}
            → {p q : DSK.comp[ var ]}
            → (m : CPS.mcont[ var ] μ)
            → (j : CPS.cont[ var ] μ)
            → DSK.Reduce p q
            → DSK.Reduce
                (DSK.plugM (dskM m) (DSK.plug (dskJ j) p))
                (DSK.plugM (dskM m) (DSK.plug (dskJ j) q))

reduce-plugF DSK.FHole red = red
reduce-plugF (DSK.FLet f p) red = reduce-plugF f (DSK.RLet₁ red)
reduce-plugG DSK.MHole red = red
reduce-plugG (DSK.MHandle g f d k h) red = reduce-plugG g (reduce-plugF f (DSK.RHandle₁ red))
reduce-plug m j p = reduce-plugG (dskM m) (reduce-plugF (dskJ j) p)


-- J'♭♭[P] = J♭♭[ J₀♭♭[P] ] where J₀[J/j] = J'
plug-J-current  : {var : Set}
                → {μ  : CPS.Mode} 
                → (j₀ : CPS.cont[ var ] CPS.current)
                → (j  : CPS.cont[ var ] μ)
                → (p  : DSK.comp[ var ])
                → DSK.plug (dskJ (CPS.JSubstJ j₀ j)) p
                ≡ DSK.plug (dskJ j) (DSK.plug (dskJ j₀) p)
plug-J-current CPS.JVar j p = refl
plug-J-current (CPS.JCons (CPS.KFun q) j₀) j p = plug-J-current j₀ j (DSK.Let p (λ x → dskP (q x)))

-- J₀[J/j] = J₀
JSubst-stored : {var : Set}
              → {μ  : CPS.Mode}
              → (j₀ : CPS.cont[ var ] CPS.stored)
              → (j  : CPS.cont[ var ] μ)
              → CPS.JSubstJ j₀ j ≡ j₀
JSubst-stored CPS.JNil j = refl
JSubst-stored (CPS.JCons k j₀) j = cong (CPS.JCons k) (JSubst-stored j₀ j)

-- (M'♯♯[ J'♭♭[P] ]) = M♯♯[ J♭♭[ M₀♯♯[ J₀♭♭[P] ] ] ]
--   where M₀[M/m, J/j] = M' and J₀[J/j] = J'
plug-JM : {var : Set}
        → {μ ν : CPS.Mode}
        → (j₀ : CPS.cont[ var ] ν)
        → (m₀ : CPS.mcont[ var ] ν)
        → (j  : CPS.cont[ var ] μ)
        → (m  : CPS.mcont[ var ] μ)
        → (p  : DSK.comp[ var ])
        → DSK.plugM (dskM (CPS.JMSubstM m₀ j m))
              (DSK.plug (dskJ (CPS.JSubstJ j₀ j)) p)
        ≡ DSK.plugM (dskM m)
            (DSK.plug (dskJ j)
              (DSK.plugM (dskM m₀)
                (DSK.plug (dskJ j₀) p)))
plug-JM CPS.JVar CPS.MVar j m p =
  begin
    DSK.plugM (dskM (CPS.JMSubstM CPS.MVar j m))
      (DSK.plug (dskJ (CPS.JSubstJ CPS.JVar j)) p)
  ≡⟨ refl ⟩
    DSK.plugM (dskM m) (DSK.plug (dskJ j) p)
  ≡⟨ refl ⟩
    DSK.plugM (dskM m)
      (DSK.plug (dskJ j)
       (DSK.plugM (dskM CPS.MVar) (DSK.plug (dskJ CPS.JVar) p)))
  ∎
  where open ≡-Reasoning
plug-JM (CPS.JCons (CPS.KFun q) j₀) CPS.MVar j m p = 
  begin
    DSK.plugM (dskM (CPS.JMSubstM CPS.MVar j m))
      (DSK.plug (dskJ (CPS.JSubstJ (CPS.JCons (CPS.KFun q) j₀) j)) p)
  ≡⟨ refl ⟩
    DSK.plugM (dskM m)
      (DSK.plug (dskJ (CPS.JSubstJ j₀ j)) (DSK.Let p (λ x → dskP (q x))))
  ≡⟨ cong (DSK.plugM (dskM m)) (plug-J-current (CPS.JCons (CPS.KFun q) j₀) j p) ⟩
    DSK.plugM (dskM m)
      (DSK.plug (dskJ j) (DSK.plug (dskJ (CPS.JCons (CPS.KFun q) j₀)) p))
  ≡⟨ refl ⟩
    DSK.plugM (dskM m)
      (DSK.plug (dskJ j) (DSK.plug (dskJ j₀) (DSK.Let p (λ x → dskP (q x)))))
  ≡⟨ refl ⟩
    DSK.plugM (dskM m)
      (DSK.plug (dskJ j)
       (DSK.plugM (dskM CPS.MVar)
        (DSK.plug (dskJ (CPS.JCons (CPS.KFun q) j₀)) p)))
  ∎
  where open ≡-Reasoning
plug-JM j₀ (CPS.MCons j₁ d k h m₁) j m p = 
  begin
      DSK.plugM (dskM (CPS.JMSubstM (CPS.MCons j₁ d k h m₁) j m))
        (DSK.plug (dskJ (CPS.JSubstJ j₀ j)) p)
    ≡⟨ refl ⟩
      DSK.plugM (dskM (CPS.JMSubstM m₁ j m))
        (DSK.plug (dskJ (CPS.JSubstJ j₁ j))
         (DSK.Handle (dskDepth d) (DSK.plug (dskJ (CPS.JSubstJ j₀ j)) p)
          (dskHret k) (dskH h)))
    ≡⟨ cong (λ j' → DSK.plugM (dskM (CPS.JMSubstM m₁ j m))
        (DSK.plug (dskJ (CPS.JSubstJ j₁ j))
         (DSK.Handle (dskDepth d) (DSK.plug (dskJ j') p)
          (dskHret k) (dskH h)))) 
          (JSubst-stored j₀ j) ⟩
      DSK.plugM (dskM (CPS.JMSubstM m₁ j m))
        (DSK.plug (dskJ (CPS.JSubstJ j₁ j))
         (DSK.Handle (dskDepth d) (DSK.plug (dskJ j₀) p) (dskHret k) (dskH h)))
    ≡⟨ plug-JM j₁ m₁ j m (DSK.Handle (dskDepth d) (DSK.plug (dskJ j₀) p) (dskHret k) (dskH h))  ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j)
         (DSK.plugM (dskM m₁)
          (DSK.plug (dskJ j₁)
           (DSK.Handle (dskDepth d) (DSK.plug (dskJ j₀) p) (dskHret k) (dskH h)))))
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j)
         (DSK.plugM (dskM (CPS.MCons j₁ d k h m₁)) (DSK.plug (dskJ j₀) p)))
    ∎
    where open ≡-Reasoning


-- substitution lemmas
-- (P[J/j, M/m])♯ = M♯♯[ J♭♭[ P♯ ]]
dsk-JMsubst  : {var : Set}
            → {μ : CPS.Mode}
            → (p : CPS.term[ var ])
            → (j : CPS.cont[ var ] μ)
            → (m : CPS.mcont[ var ] μ)
            → dskP (CPS.JMSubst p j m)
            ≡ DSK.plugM (dskM m) (DSK.plug (dskJ j) (dskP p))
dsk-JMsubst (CPS.Send j v m) j' m' =
  begin
    dskP (CPS.JMSubst (CPS.Send j v m) j' m')
  ≡⟨ refl ⟩
    DSK.plugM (dskM (CPS.JMSubstM m j' m'))
      (DSK.plug (dskJ (CPS.JSubstJ j j')) (DSK.Return (dskV v)))
  ≡⟨ plug-JM j m j' m' (DSK.Return (dskV v)) ⟩
    DSK.plugM (dskM m')
      (DSK.plug (dskJ j')
       (DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v)))))
  ≡⟨ refl ⟩
    DSK.plugM (dskM m') (DSK.plug (dskJ j') (dskP (CPS.Send j v m)))
  ∎
  where open ≡-Reasoning
dsk-JMsubst (CPS.Add j v w m) j' m' = plug-JM j m j' m' (DSK.Add (dskV v) (dskV w))
dsk-JMsubst (CPS.App v w j m) j' m' = plug-JM j m j' m' (DSK.App (dskV v) (dskV w))
dsk-JMsubst (CPS.Op m v j) j' m'    = plug-JM j m j' m' (DSK.Op (dskV v))

-- substitution lemmas
interleaved mutual
  -- P[V/x] = P' implies P♯[V♮/x] = P'♯
  dsk-subst  : {var : Set}
            → {p  : var → CPS.term[ var ]}
            → {p' : CPS.term[ var ]}
            → {v : CPS.value[ var ]}
            → (sub : CPS.VSubst p v p')
            → DSK.Subst
                (λ x → dskP (p x)) (dskV v) (dskP p')
  -- V[W/x] = V' implies V♮[W♮/x] = V'♮
  dsk-substV : {var : Set}
            → {v : var → CPS.value[ var ]}
            → {w v' : CPS.value[ var ]}
            → (sub : CPS.VSubstV v w v')
            → DSK.SubstV 
                (λ x → dskV (v x)) (dskV w) (dskV v')
  -- J[V/x] = J' and P[V/x] = P' implies (J♭♭[P])[V♮/x] = J'♭♭[P']
  dsk-substJ : {var : Set}
            → {μ  : CPS.Mode}
            → {j  : var → CPS.cont[ var ] μ}
            → {j' : CPS.cont[ var ] μ}
            → {v  : CPS.value[ var ]}
            → {p  : var → DSK.comp[ var ]}
            → {p' : DSK.comp[ var ]}
            → (subj : CPS.VSubstJ j v j')
            → (subp : DSK.Subst p (dskV v) p')
            → DSK.Subst
                (λ x → DSK.plug (dskJ (j x)) (p x))
                (dskV v)
                (DSK.plug (dskJ j') p')
  -- M[V/x] = M' and P[V/x] = P' implies (M♯♯[P])[V♮/x] = M'♯♯[P']
  dsk-substM : {var : Set}
            → {μ  : CPS.Mode}
            → {m  : var → CPS.mcont[ var ] μ}
            → {m' : CPS.mcont[ var ] μ}
            → {v  : CPS.value[ var ]}
            → {p  : var → DSK.comp[ var ]}
            → {p' : DSK.comp[ var ]}
            → (subm : CPS.VSubstM m v m')
            → (subp : DSK.Subst p (dskV v) p')
            → DSK.Subst
                (λ x → DSK.plugM (dskM (m x)) (p x))
                (dskV v)
                (DSK.plugM (dskM m') p')
  
  dsk-substV CPS.sVar= = DSK.sVar=
  dsk-substV CPS.sVar≠ = DSK.sVar≠
  dsk-substV CPS.sNum = DSK.sNum
  dsk-substV (CPS.sFun x) = DSK.sFun λ v → dsk-subst (x v)

  dsk-substJ CPS.sJVar subp = subp
  dsk-substJ CPS.sJNil subp = subp
  dsk-substJ (CPS.sJCons (CPS.sKFun q) subj) subp =
      dsk-substJ subj (DSK.sLet subp λ v → dsk-subst (q v))

  dsk-substM CPS.sMVar subp = subp
  dsk-substM (CPS.sMCons subj (CPS.sKFun x) (CPS.sHFun q) subm) subp = 
        dsk-substM subm 
            (dsk-substJ subj (DSK.sHandle subp (λ v → dsk-subst (x v)) λ v k → dsk-subst (q v k)))

  dsk-subst (CPS.sSend subj subv subm) = dsk-substM subm (dsk-substJ subj (DSK.sReturn (dsk-substV subv)))
  dsk-subst (CPS.sAdd subj subv subw subm) = dsk-substM subm (dsk-substJ subj (DSK.sAdd (dsk-substV subv) (dsk-substV subw)))
  dsk-subst (CPS.sApp subv subw subj subm) = dsk-substM subm (dsk-substJ subj (DSK.sApp (dsk-substV subv) (dsk-substV subw)))
  dsk-subst (CPS.sOp subm subv subj) = dsk-substM subm (dsk-substJ subj (DSK.sOp (dsk-substV subv)))

-- P[V/x, W/y] = P' implies P♯[V♮/x, W♮/y] = P'♯
dsk-subst2 : {var : Set}
          → {p : var → var → CPS.term[ var ]}
          → {v w : CPS.value[ var ]}
          → {q : CPS.term[ var ]}
          → CPS.VSubst2 p v w q 
          → DSK.Subst2 
              (λ x k → dskP (p x k))
              (dskV v) (dskV w)
              (dskP q)
dsk-subst2 (CPS.sSubst2 subx suby) = DSK.sSubst2 (λ y → dsk-subst (subx y)) (dsk-subst suby)

-- 
dsk-openJ  : {var : Set}
          → (j : CPS.cont[ var ] CPS.stored)
          → dskJ (CPS.openJ j) ≡ dskJ j
dsk-openJ CPS.JNil = refl
dsk-openJ (CPS.JCons (CPS.KFun p) j) = cong (λ j' → DSK.FLet j' (λ x → dskP (p x))) (dsk-openJ j)

interleaved mutual 
  -- P →* Q implies P♯ →* Q♯
  correctP  : {var : Set}
            → {p q : CPS.term[ var ]}
            → CPS.Reduce p q
            → DSK.Reduce (dskP p) (dskP q)
  
  -- J →* J' implies J♭♭[P] →* J'♭♭[P]
  correctJ  : {var : Set}
            → {μ : CPS.Mode}
            → {j j' : CPS.cont[ var ] μ}
            → (p : DSK.comp[ var ])
            → CPS.ReduceJ j j'
            → DSK.Reduce (DSK.plug (dskJ j) p) (DSK.plug (dskJ j') p)
  -- M →* M' implies M♯♯[P] →* M'♯♯[P]
  correctM  : {var : Set}
            → {μ : CPS.Mode}
            → {m m' : CPS.mcont[ var ] μ}
            → (p : DSK.comp[ var ])
            → CPS.ReduceM m m'
            → DSK.Reduce (DSK.plugM (dskM m) p) (DSK.plugM (dskM m') p)
  -- V →* V' implies V♮ →* V'♮
  correctV  : {var : Set}
            → {v v' : CPS.value[ var ]}
            → CPS.ReduceV v v' 
            → DSK.ReduceV (dskV v) (dskV v')
  -- K →* K' implies K♭ →* K'♭
  correctK  : {var : Set}
            → {k k' : CPS.frame[ var ]}
            → (p : DSK.comp[ var ])
            → CPS.ReduceK k k'
            → DSK.Reduce (DSK.plug (dskK k) p) (DSK.plug (dskK k') p)
  -- H →* H' implies H‡ →* H'‡
  correctH  : {var : Set}
            → {h h' : CPS.handler[ var ]}
            → CPS.ReduceH h h'
            → (v r : var)
            → DSK.Reduce (dskH h v r) (dskH h' v r)
  correctHret : {var : Set} 
              → {k k' : CPS.frame[ var ]}
              → CPS.ReduceK k k'
              → (x : var)
              → DSK.Reduce (dskHret k x) (dskHret k' x)

  correctV CPS.REtaV = DSK.REtaV
  correctV (CPS.RFun x) = DSK.RFun λ v → correctP (x v)
  correctV CPS.RId = DSK.RId
  correctV (CPS.RTrans u v w v₁ v₂) = DSK.RTrans (dskV u) (dskV v) (dskV w) (correctV v₁) (correctV v₂)

  correctK p (CPS.RKFun x) = DSK.RLet₂ λ v → correctP (x v)
  correctK p CPS.RId = DSK.RId
  correctK p (CPS.RTrans k₁ k₂ k₃ k k₄) = DSK.RTrans (DSK.plug (dskK k₁) p) (DSK.plug (dskK k₂) p) (DSK.plug (dskK k₃) p) (correctK p k) (correctK p k₄)

  correctH (CPS.RHFun {p} {p'} x) v r = correctP (x v r) 
  correctH CPS.RId v r = DSK.RId
  correctH (CPS.RTrans h₁ h₂ h₃ h h₄) v r = DSK.RTrans (dskH h₁ v r) (dskH h₂ v r) (dskH h₃ v r) (correctH h v r) (correctH h₄ v r)

  correctHret (CPS.RKFun f) x = correctP (f x)
  correctHret CPS.RId x = DSK.RId
  correctHret (CPS.RTrans k₁ k₂ k₃ h h₁) x = DSK.RTrans (dskHret k₁ x) (dskHret k₂ x) (dskHret k₃ x) (correctHret h x) (correctHret h₁ x)

  correctJ p (CPS.REtaLet {j = j}) = reduce-plugF (dskJ j) DSK.REtaLet
  correctJ p (CPS.RAssoc {k₁ = CPS.KFun q} {k₂ = CPS.KFun r} {j = j}) = 
    begin
      DSK.plug (dskJ (CPS.JCons (CPS.KFun q) (CPS.JCons (CPS.KFun r) j))) p
    ⟶⟨ reduce-plugF (dskJ j) DSK.RAssoc ⟩
      DSK.plug (dskJ j)
        (DSK.Let p (λ x → 
            DSK.Let (dskP (q x)) (λ x₁ → dskP (r x₁))))
    ≡⟨ cong (λ body → DSK.plug (dskJ j) (DSK.Let p body)) 
        (extensionality λ x → 
          sym (dsk-JMsubst (q x) (CPS.JCons (CPS.KFun r) CPS.JVar) CPS.MVar)) ⟩
      DSK.plug (dskJ j) 
        (DSK.Let p (λ x → 
            dskP (CPS.JMSubst (q x) (CPS.JCons (CPS.KFun r) CPS.JVar) CPS.MVar)))
    ≡⟨ refl ⟩
      DSK.plug
        (dskJ (CPS.JCons (CPS.composeK (CPS.KFun q) (CPS.KFun r)) j)) p
    ∎
    where open DSK.Reasoning
  correctJ p (CPS.RJConsK {k = CPS.KFun f} {CPS.KFun f'} {j = j} red) = reduce-plugF (dskJ j) (correctK p red)
  correctJ p (CPS.RJConsJ {k = CPS.KFun q} red) = correctJ (DSK.Let p (λ x → dskP (q x))) red

  correctJ p CPS.RId = DSK.RId
  correctJ p (CPS.RTrans j₁ j₂ j₃ j j₄) = DSK.RTrans (DSK.plug (dskJ j₁) p) (DSK.plug (dskJ j₂) p) (DSK.plug (dskJ j₃) p) (correctJ p j) (correctJ p j₄)

  correctM p (CPS.RMConsJ {j = j} {j'} {d} {k} {h} {m} red) = 
    begin
      DSK.plugM (dskM (CPS.MCons j d k h m)) p
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)))
    ⟶⟨ reduce-plugG (dskM m) (correctJ (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)) red) ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j') (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)))
    ≡⟨ refl ⟩
      DSK.plugM (dskM (CPS.MCons j' d k h m)) p
    ∎
    where open DSK.Reasoning
  correctM p (CPS.RMConsH  {j = j} {d} {k} {h} {h'} {m} red) = 
    begin
      DSK.plugM (dskM (CPS.MCons j d k h m)) p
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)))
    ⟶⟨ reduce-plug m j (DSK.RHandle₃ (λ y k' → correctH red y k')) ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h')))
    ≡⟨ refl ⟩
      DSK.plugM (dskM (CPS.MCons j d k h' m)) p
    ∎
    where open DSK.Reasoning
  correctM p (CPS.RMConsM {j = j} {d} {k} {h} {m} {m'} red) = 
    begin
      DSK.plugM (dskM (CPS.MCons j d k h m)) p
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)))
    ⟶⟨ correctM (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h))) red ⟩
      DSK.plugM (dskM m')
        (DSK.plug (dskJ j) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)))
    ≡⟨ refl ⟩
      DSK.plugM (dskM (CPS.MCons j d k h m')) p
    ∎
    where open DSK.Reasoning
  correctM p (CPS.RMConsK {j = j} {k = k} {k' = k'} {h = h} {m = m} x) = reduce-plug m j (DSK.RHandle₂ (correctHret x))

  correctM p CPS.RId = DSK.RId
  correctM p (CPS.RTrans m₁ m₂ m₃ m m₄) = DSK.RTrans (DSK.plugM (dskM m₁) p) (DSK.plugM (dskM m₂) p) (DSK.plugM (dskM m₃) p) (correctM p m) (correctM p m₄)

  correctP (CPS.RBetaV {p = p} {v} {j} {m} {p'} x) = 
    begin
      dskP (CPS.App (CPS.Fun p) v j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.App (DSK.Fun (λ x → dskP (p x))) (dskV v)))
    ⟶⟨ reduce-plug m j (DSK.RBetaV (dsk-subst x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (dskP p'))
    ≡⟨ sym (dsk-JMsubst p' j m) ⟩
      dskP (CPS.JMSubst p' j m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RBetaLet {p = p} {v} {j} {m} {p'} x) =
    begin
      dskP (CPS.Send (CPS.JCons (CPS.KFun p) j) v m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j) (DSK.Let (DSK.Return (dskV v)) (λ x → dskP (p x))))
    ⟶⟨ reduce-plug m j (DSK.RBetaLet (dsk-subst x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (dskP p'))
    ≡⟨ sym (dsk-JMsubst p' j m) ⟩
      dskP (CPS.JMSubst p' j m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RDelta+ {j = j} {n₁} {n₂} {m}) = 
    begin
      dskP (CPS.Add j (CPS.Num n₁) (CPS.Num n₂) m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (DSK.Num n₁) (DSK.Num n₂)))
    ⟶⟨ reduce-plug m j DSK.RDelta+ ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (DSK.Num (n₁ + n₂))))
    ≡⟨ sym (dsk-JMsubst (CPS.Send CPS.JVar (CPS.Num (n₁ + n₂)) CPS.MVar) j m) ⟩
      dskP
        (CPS.JMSubst (CPS.Send CPS.JVar (CPS.Num (n₁ + n₂)) CPS.MVar) j m)
    ≡⟨ refl ⟩
      dskP (CPS.Send j (CPS.Num (n₁ + n₂)) m)
    ∎
    where open DSK.Reasoning
  -- congruence rules
  correctP (CPS.RSendJ {j = j} {j'} {v} {m} x) = 
    begin
      dskP (CPS.Send j v m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v)))
    ⟶⟨ reduce-plugG (dskM m) (correctJ (DSK.Return (dskV v)) x) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j') (DSK.Return (dskV v)))
    ≡⟨ refl ⟩
      dskP (CPS.Send j' v m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RSendV {j = j} {v} {v'} {m} x) =
    begin
      dskP (CPS.Send j v m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v)))
    ⟶⟨ reduce-plug m j (DSK.RReturn (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v')))
    ≡⟨ refl ⟩
      dskP (CPS.Send j v' m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RSendM {j = j} {v} {m} {m'} x) =
    begin
      dskP (CPS.Send j v m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v)))
    ⟶⟨ correctM (DSK.plug (dskJ j) (DSK.Return (dskV v))) x ⟩
      DSK.plugM (dskM m') (DSK.plug (dskJ j) (DSK.Return (dskV v)))
    ≡⟨ refl ⟩
      dskP (CPS.Send j v m')
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAppV {v = v} {v'} {w} {j} {m} x) =
    begin
      dskP (CPS.App v w j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
    ⟶⟨ reduce-plug m j (DSK.RApp₁ (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v') (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.App v' w j m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAppW {v = v} {w} {w'} {j} {m} x) =
    begin
      dskP (CPS.App v w j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
    ⟶⟨ reduce-plug m j (DSK.RApp₂ (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w')))
    ≡⟨ refl ⟩
      dskP (CPS.App v w' j m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAppJ {v = v} {w} {j} {j'} {m} x) =
    begin
      dskP (CPS.App v w j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
    ⟶⟨ reduce-plugG (dskM m) (correctJ (DSK.App (dskV v) (dskV w)) x) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j') (DSK.App (dskV v) (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.App v w j' m)
    ∎
    where open DSK.Reasoning 
  correctP (CPS.RAppM {v = v} {w} {j} {m} {m'} x) =
    begin
      dskP (CPS.App v w j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
    ⟶⟨ correctM (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w))) x ⟩
      DSK.plugM (dskM m') (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.App v w j m')
    ∎
    where open DSK.Reasoning 
  correctP (CPS.RAddV {v = v} {v'} {w} {j} {m} x) = 
    begin
      dskP (CPS.Add j v w m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
    ⟶⟨ reduce-plug m j (DSK.RAdd₁ (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v') (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.Add j v' w m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAddW {v = v} {w} {w'} {j} {m} x) = 
    begin
      dskP (CPS.Add j v w m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
    ⟶⟨ reduce-plug m j (DSK.RAdd₂ (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w')))
    ≡⟨ refl ⟩
      dskP (CPS.Add j v w' m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAddJ {v = v} {w} {j} {j'} {m} x) = 
    begin
      dskP (CPS.Add j v w m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
    ⟶⟨ reduce-plugG (dskM m) (correctJ (DSK.Add (dskV v) (dskV w)) x) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j') (DSK.Add (dskV v) (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.Add j' v w m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RAddM {v = v} {w} {j} {m} {m'} x) = 
    begin
      dskP (CPS.Add j v w m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
    ⟶⟨ correctM (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w))) x ⟩
      DSK.plugM (dskM m') (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w)))
    ≡⟨ refl ⟩
      dskP (CPS.Add j v w m')
    ∎
    where open DSK.Reasoning
  correctP (CPS.ROpJ {j = j} {j'} {v} {m} x) = 
    begin
      dskP (CPS.Op m v j)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v)))
    ⟶⟨ reduce-plugG (dskM m) (correctJ (DSK.Op (dskV v)) x) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j') (DSK.Op (dskV v)))
    ≡⟨ refl ⟩
      dskP (CPS.Op m v j')
    ∎
    where open DSK.Reasoning
  correctP (CPS.ROpV {j = j} {v} {v'} {m} x) = 
    begin
      dskP (CPS.Op m v j)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v)))
    ⟶⟨ reduce-plug m j (DSK.ROp (correctV x)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v')))
    ≡⟨ refl ⟩
      dskP (CPS.Op m v' j)
    ∎
    where open DSK.Reasoning
  correctP (CPS.ROpM {j = j} {v} {m} {m'} x) = 
    begin
      dskP (CPS.Op m v j)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v)))
    ⟶⟨ correctM (DSK.plug (dskJ j) (DSK.Op (dskV v))) x ⟩
      DSK.plugM (dskM m') (DSK.plug (dskJ j) (DSK.Op (dskV v)))
    ≡⟨ refl ⟩
      dskP (CPS.Op m' v j)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RHandleRet {j = j} {d} {v} {p} {h} {m} {p'} sub) =
    begin
      dskP (CPS.Send CPS.JNil v (CPS.MCons j d (CPS.KFun p) h m))
    ≡⟨ refl ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j)
         (DSK.Handle (dskDepth d) (DSK.Return (dskV v)) (λ x → dskP (p x))
          (dskH h)))
    ⟶⟨ reduce-plug m j (DSK.RHandleRet (dsk-subst sub)) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (dskP p'))
    ≡⟨ sym (dsk-JMsubst p' j m) ⟩
      dskP (CPS.JMSubst p' j m)
    ∎
    where open DSK.Reasoning
  correctP (CPS.RHandleOpD {v = v} {jc} {j₀} {k} {m₀} {p} {p'} sub) =
    let open DSK.Reasoning in
    begin
      dskP (CPS.Op (CPS.MCons j₀ CPS.deep k (CPS.HFun p) m₀) v jc)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m₀)
        (DSK.plug (dskJ j₀)
         (DSK.Handle DSK.deep (DSK.plug (dskJ jc) (DSK.Op (dskV v))) (dskHret k)
          (λ v r → dskP (p v r))))
    ⟶⟨ reduce-plug m₀ j₀ 
        (DSK.RHandleOpD 
          {Qret = dskHret k} {Qop = λ v₁ r → dskP (p v₁ r)} {f = dskJ jc}
          {v = dskV v} {Qop' = dskP p'}
          (dsk-subst2-opD sub)) ⟩
      DSK.plugM (dskM m₀) (DSK.plug (dskJ j₀) (dskP p'))
    ≡⟨ sym (dsk-JMsubst p' j₀ m₀) ⟩
      dskP (CPS.JMSubst p' j₀ m₀)
    ∎
    where
    res₁ = CPS.Fun
            (λ y →
              CPS.Send jc (CPS.Var y)
              (CPS.MCons CPS.JVar CPS.deep k (CPS.HFun p) CPS.MVar))
    res₂ = DSK.Fun
            (λ y →
              DSK.Handle DSK.deep (DSK.plug (dskJ jc) (DSK.Return (DSK.Var y)))
              (dskHret k) (λ v₁ r → dskP (p v₁ r))) 

    res-eq : dskV res₁ ≡ res₂
    res-eq = refl
    
    dsk-subst2-opD  : CPS.VSubst2
                      p
                      v res₁
                      p' 
                   → DSK.Subst2 
                      (λ v₁ r → dskP (p v₁ r)) 
                      (dskV v) res₂
                      (dskP p')
    dsk-subst2-opD sub = 
      subst 
        (λ r →  (DSK.Subst2 
                      (λ v₁ r → dskP (p v₁ r)) 
                      (dskV v) r
                      (dskP p')))
        res-eq
        (dsk-subst2 sub)

  correctP (CPS.RHandleOpS {v = v} {jc} {j₀} {k} {m₀} {p} {p'} sub) =
    let open DSK.Reasoning in 
    begin
      dskP (CPS.Op (CPS.MCons j₀ CPS.shallow k (CPS.HFun p) m₀) v jc)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m₀)
        (DSK.plug (dskJ j₀)
         (DSK.Handle DSK.shallow (DSK.plug (dskJ jc) (DSK.Op (dskV v))) (dskHret k)
          (λ v r → dskP (p v r))))
    ⟶⟨ reduce-plug m₀ j₀ 
        (DSK.RHandleOpS 
          {Qret = dskHret k} {Qop = λ v₁ r → dskP (p v₁ r)} {f = dskJ jc} 
          {v = dskV v} {Qop' = dskP p'} (dsk-subst2-opS sub)) ⟩
      DSK.plugM (dskM m₀) (DSK.plug (dskJ j₀) (dskP p'))
    ≡⟨ sym (dsk-JMsubst p' j₀ m₀) ⟩
      dskP (CPS.JMSubst p' j₀ m₀)
    ∎
    where
    res₁ = CPS.Fun (λ y → CPS.Send (CPS.openJ jc) (CPS.Var y) CPS.MVar)
    res₂ = DSK.Fun (λ y → DSK.plug (dskJ jc) (DSK.Return (DSK.Var y)))

    res-eq : dskV res₁ ≡ res₂
    res-eq =
      begin
        dskV res₁
      ≡⟨ refl ⟩
        DSK.Fun (λ x → DSK.plug (dskJ (CPS.openJ jc)) (DSK.Return (DSK.Var x)))
      ≡⟨ cong DSK.Fun (extensionality λ x → 
          cong (λ j → (DSK.plug j (DSK.Return (DSK.Var x)))) (dsk-openJ jc)) ⟩
        DSK.Fun (λ y → DSK.plug (dskJ jc) (DSK.Return (DSK.Var y)))
      ≡⟨ refl ⟩
        res₂
      ∎
      where open ≡-Reasoning

    dsk-subst2-opS : CPS.VSubst2
                      p
                      v res₁
                      p' 
                  → DSK.Subst2 
                      (λ v₁ r → dskP (p v₁ r)) 
                      (dskV v) res₂
                      (dskP p')
    dsk-subst2-opS sub = 
      subst 
        (λ r → DSK.Subst2 
                      (λ v₁ r → dskP (p v₁ r)) 
                      (dskV v) r
                      (dskP p'))
        res-eq
        (dsk-subst2 sub)
  
  correctP CPS.RId = DSK.RId
  correctP (CPS.RTrans p q r p₁ p₂) = DSK.RTrans (dskP p) (dskP q) (dskP r) (correctP p₁) (correctP p₂)
