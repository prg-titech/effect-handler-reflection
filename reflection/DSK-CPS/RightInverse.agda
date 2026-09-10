module DSK-CPS.RightInverse where

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _,_; ∃; Σ-syntax; ∃-syntax)

import DSK 
import CPS 
open import DSK-CPS
open import CPS-DSK
open import Extensionality

correctDepth : (d : CPS.Depth) → cpskDepth (dskDepth d) ≡ d
correctDepth CPS.shallow = refl
correctDepth CPS.deep    = refl

baseJ : {var : Set} → (μ : CPS.Mode) → CPS.cont[ var ] μ
baseJ CPS.current = CPS.JVar
baseJ CPS.stored  = CPS.JNil

interleaved mutual
  -- (ds P) : j : m = P 
  correctP  : {var : Set}
            → (p : CPS.term[ var ])
            → cpskP (dskP p) CPS.JVar CPS.MVar ≡ p
  -- (M♯♯[ J♭♭[ P ]]) : j : m = P : J : M
  correctJM : {μ : CPS.Mode}
            → {var : Set}
            → (m : CPS.mcont[ var ] μ)
            → (j : CPS.cont[ var ] μ)
            → (p : DSK.comp[ var ])
            → cpskP (DSK.plugM (dskM m) (DSK.plug (dskJ j) p)) CPS.JVar CPS.MVar
            ≡ cpskP p j m 
  -- (J♭♭[ P ]) : (baseJ μ) : M = P : J : M
  -- where baseJ current = j
  --       baseJ stored  = () 
  correctJ  : {μ : CPS.Mode}
            → {var : Set}
            → (m : CPS.mcont[ var ] μ)
            → (j : CPS.cont[ var ] μ)
            → (p : DSK.comp[ var ])
            → cpskP (DSK.plug (dskJ j) p) (baseJ μ) m 
            ≡ cpskP p j m
  -- cpskV (dskV V) = V
  correctV  : {var : Set}
            → (v : CPS.value[ var ])
            → cpskV (dskV v) ≡ v
  -- λx. λj. λm. (cps (ds P)) ≡ λx. λj. λm. P
  correctK  : {var : Set}
            → (q : var → CPS.term[ var ])
            → CPS.KFun (λ x → cpskP (dskP (q x)) CPS.JVar CPS.MVar)
            ≡ CPS.KFun q
  -- λv. λr. λj. λm. (cps (ds P)) ≡ λv. λr. λj. λm. P
  correctH  : {var : Set}
            → (h : CPS.handler[ var ])
            → CPS.HFun (λ v r → cpskP (dskH h v r) CPS.JVar CPS.MVar) 
            ≡ h
  -- λv. λj. λm. (cps (ds P)) ≡ λv. λj. λm. P
  correctHret : {var : Set}
              → (k : CPS.frame[ var ])
              → CPS.KFun (λ x → cpskP (dskHret k x) CPS.JVar CPS.MVar)
              ≡ k

  correctHret (CPS.KFun q) = correctK q
  
  correctP (CPS.Send j v m) = 
    begin
      cpskP (dskP (CPS.Send j v m)) CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return (dskV v))))
        CPS.JVar CPS.MVar
    ≡⟨ correctJM m j (DSK.Return (dskV v)) ⟩
      cpskP (DSK.Return (dskV v)) j m
    ≡⟨ refl ⟩
      CPS.Send j (cpskV (dskV v)) m
    ≡⟨ cong (λ v' → CPS.Send j v' m) (correctV v) ⟩
      CPS.Send j v m
    ∎
  correctP (CPS.Add j v w m) = 
    begin
      cpskP (dskP (CPS.Add j v w m)) CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add (dskV v) (dskV w))))
        CPS.JVar CPS.MVar
    ≡⟨ correctJM m j (DSK.Add (dskV v) (dskV w)) ⟩
      cpskP (DSK.Add (dskV v) (dskV w)) j m
    ≡⟨ refl ⟩
      CPS.Add j (cpskV (dskV v)) (cpskV (dskV w)) m
    ≡⟨ cong₂ (λ v' w' → CPS.Add j v' w' m) (correctV v) (correctV w) ⟩
      CPS.Add j v w m
    ∎
  correctP (CPS.App v w j m) = 
    begin
      cpskP (dskP (CPS.App v w j m)) CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App (dskV v) (dskV w))))
        CPS.JVar CPS.MVar
    ≡⟨ correctJM m j (DSK.App (dskV v) (dskV w)) ⟩
      cpskP (DSK.App (dskV v) (dskV w)) j m
    ≡⟨ refl ⟩
      CPS.App (cpskV (dskV v)) (cpskV (dskV w)) j m
    ≡⟨ cong₂ (λ v' w' → CPS.App v' w' j m) (correctV v) (correctV w) ⟩
      CPS.App v w j m
    ∎
  correctP (CPS.Op m v j) = 
    begin
      cpskP (dskP (CPS.Op m v j)) CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV v)))) CPS.JVar
        CPS.MVar
    ≡⟨ correctJM m j (DSK.Op (dskV v)) ⟩
      cpskP (DSK.Op (dskV v)) j m
    ≡⟨ refl ⟩
      CPS.Op m (cpskV (dskV v)) j
    ≡⟨ cong (λ v' → CPS.Op m v' j) (correctV v) ⟩
      CPS.Op m v j
    ∎

  correctJM CPS.MVar CPS.JVar p = refl
  correctJM CPS.MVar (CPS.JCons k j) p =
    begin
      cpskP (DSK.plugM (dskM CPS.MVar) (DSK.plug (dskJ (CPS.JCons k j)) p))
        CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plug (dskJ (CPS.JCons k j)) p) CPS.JVar CPS.MVar
    ≡⟨ correctJ CPS.MVar (CPS.JCons k j) p ⟩
      cpskP p (CPS.JCons k j) CPS.MVar
    ∎
  correctJM (CPS.MCons j₀ d k h m₀) CPS.JNil p =
    begin
      cpskP
        (DSK.plugM (dskM (CPS.MCons j₀ d k h m₀)) (DSK.plug (dskJ CPS.JNil) p))
        CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP (DSK.plugM (dskM m₀) (DSK.plug (dskJ j₀) (DSK.Handle (dskDepth d) p (dskHret k) (dskH h))))
        CPS.JVar CPS.MVar
    ≡⟨ correctJM m₀ j₀ (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)) ⟩
      cpskP (DSK.Handle (dskDepth d) p (dskHret k) (dskH h)) j₀ m₀
    ≡⟨ cong (λ d → cpskP p CPS.JNil (CPS.MCons j₀ d k' h' m₀)) (correctDepth d) ⟩
      cpskP p CPS.JNil (CPS.MCons j₀ d k' h' m₀)
    ≡⟨ cong₂ (λ k' h' → cpskP p CPS.JNil (CPS.MCons j₀ d k' h' m₀)) (correctHret k) (correctH h) ⟩
      cpskP p CPS.JNil (CPS.MCons j₀ d k h m₀)
    ∎
    where
      k' = CPS.KFun (λ v → cpskP (dskHret k v) CPS.JVar CPS.MVar)
      h' = CPS.HFun (λ v r → cpskP (dskH h v r) CPS.JVar CPS.MVar)
  correctJM (CPS.MCons j₀ d r h m₀) (CPS.JCons k j) p =
    begin
      cpskP
        (DSK.plugM (dskM (CPS.MCons j₀ d r h m₀))
         (DSK.plug (dskJ (CPS.JCons k j)) p))
        CPS.JVar CPS.MVar
    ≡⟨ refl ⟩
      cpskP
        (DSK.plugM (dskM m₀)
         (DSK.plug (dskJ j₀)
          (DSK.Handle (dskDepth d) (DSK.plug (dskJ (CPS.JCons k j)) p) (dskHret r) (dskH h))))
        CPS.JVar CPS.MVar
    ≡⟨ correctJM m₀ j₀ (DSK.Handle (dskDepth d) (DSK.plug (dskJ (CPS.JCons k j)) p) (dskHret r) (dskH h)) ⟩
      cpskP (DSK.Handle (dskDepth d) (DSK.plug (dskJ (CPS.JCons k j)) p) (dskHret r) (dskH h)) j₀ m₀
    ≡⟨ cong (λ d → cpskP (DSK.plug (dskJ (CPS.JCons k j)) p) CPS.JNil (CPS.MCons j₀ d r' h' m₀)) (correctDepth d) ⟩
      cpskP (DSK.plug (dskJ (CPS.JCons k j)) p) CPS.JNil
        (CPS.MCons j₀ d r' h' m₀)
    ≡⟨ correctJ (CPS.MCons j₀ d r' h' m₀) (CPS.JCons k j) p ⟩
      cpskP p (CPS.JCons k j) (CPS.MCons j₀ d r' h' m₀)
    ≡⟨ cong₂ (λ r' h' → cpskP p (CPS.JCons k j) (CPS.MCons j₀ d r' h' m₀)) (correctHret r) (correctH h) ⟩
      cpskP p (CPS.JCons k j) (CPS.MCons j₀ d r h m₀)
    ∎
    where 
      r' = CPS.KFun (λ v → cpskP (dskHret r v) CPS.JVar CPS.MVar)
      h' = CPS.HFun (λ v r → cpskP (dskH h v r) CPS.JVar CPS.MVar)


  correctJ m CPS.JVar p = 
      begin
        cpskP (DSK.plug (dskJ CPS.JVar) p) (baseJ CPS.current) m
      ≡⟨ refl ⟩
        cpskP p CPS.JVar m
      ∎
  correctJ m CPS.JNil p = 
    begin
      cpskP (DSK.plug (dskJ CPS.JNil) p) (baseJ CPS.stored) m
    ≡⟨ refl ⟩
      cpskP p CPS.JNil m
    ∎
  correctJ {μ} m (CPS.JCons (CPS.KFun q) j) p =
    begin
      cpskP (DSK.plug (dskJ (CPS.JCons (CPS.KFun q) j)) p) (baseJ μ) m
    ≡⟨ correctJ m j (DSK.Let p (λ x → dskP (q x))) ⟩
      cpskP (DSK.Let p (λ x → dskP (q x))) j m
    ≡⟨ refl ⟩
      cpskP p (CPS.JCons (CPS.KFun q') j) m
    ≡⟨ cong (λ q' → cpskP p (CPS.JCons q' j) m) (correctK q) ⟩
      cpskP p (CPS.JCons (CPS.KFun q) j) m
    ∎
    where
      q' = λ v → cpskP (dskP (q v)) CPS.JVar CPS.MVar

  correctV (CPS.Var x) = refl
  correctV (CPS.Num n) = refl
  correctV (CPS.Fun p) = 
    begin
      cpskV (dskV (CPS.Fun p))
    ≡⟨ refl ⟩
      CPS.Fun p'
    ≡⟨ cong CPS.Fun p'≡p ⟩
      CPS.Fun p
    ∎
    where 
      p' = λ x → cpskP (dskP (p x)) CPS.JVar CPS.MVar
      p'≡p = extensionality λ x → correctP (p x)
  
  correctK f =
    begin
      CPS.KFun f'
    ≡⟨ cong CPS.KFun f'≡f ⟩
      CPS.KFun f
    ∎
    where
      f' = λ x → cpskP (dskP (f x)) CPS.JVar CPS.MVar
      f'≡f = extensionality λ x → correctP (f x)
  
  correctH (CPS.HFun h) = 
    begin
      CPS.HFun h'
    ≡⟨ cong CPS.HFun h'≡h ⟩
      CPS.HFun h
    ∎
    where 
      h' = λ v r → cpskP (dskP (h v r)) CPS.JVar CPS.MVar
      h'≡h = extensionality λ x →
                extensionality λ y → correctP (h x y)
