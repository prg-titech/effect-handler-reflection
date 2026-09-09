module DSK-CPS.LeftInverse where

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning

import DSK 
import CPS 
open import DSK-CPS
open import CPS-DSK
open import Extensionality


correctDepth : (d : DSK.Depth) → dskDepth (cpskDepth d) ≡ d
correctDepth DSK.shallow = refl
correctDepth DSK.deep    = refl

interleaved mutual
  -- dsk (P : J : M) = M♯♯[ J♭♭[ P ]]
  correctP : {μ : CPS.Mode}
           → {var : Set} 
           → (p : DSK.comp[ var ]) 
           → (j : CPS.cont[ var ] μ)
           → (m : CPS.mcont[ var ] μ)
           → dskP (cpskP p j m)
           ≡ DSK.plugM (dskM m) (DSK.plug (dskJ j) p)
  -- dskV (cpskV V) = V 
  correctV : {var : Set} 
           → (v : DSK.value[ var ]) 
           → dskV (cpskV v) ≡ v


  correctV (DSK.Var x) = refl
  correctV (DSK.Num n) = refl
  correctV (DSK.Fun p) = 
    begin
      dskV (cpskV (DSK.Fun p))
    ≡⟨ refl ⟩
      DSK.Fun p'
    ≡⟨ cong DSK.Fun p'≡p ⟩
      DSK.Fun p
    ∎
    where 
      p' = λ x → dskP (cpskP (p x) CPS.JVar CPS.MVar)
      p'≡p = extensionality λ x → correctP (p x) CPS.JVar CPS.MVar
  
  correctP (DSK.Return v) j m = 
    begin
      dskP (cpskP (DSK.Return v) j m)
    ≡⟨ refl ⟩ 
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.Return (dskV (cpskV v))))
    ≡⟨ cong 
        (λ v' → DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Return v'))) 
        (correctV v) ⟩ 
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.Return v)) 
    ∎

  correctP (DSK.App v w) j m =
    begin 
      dskP (cpskP (DSK.App v w) j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.App (dskV (cpskV v)) (dskV (cpskV w))))
    ≡⟨ cong₂ 
        (λ v' w' → DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.App v' w'))) 
          (correctV v) (correctV w) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.App v w))
    ∎ 

  correctP (DSK.Add v w) j m =
    begin 
      dskP (cpskP (DSK.Add v w) j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.Add (dskV (cpskV v)) (dskV (cpskV w))))
    ≡⟨ cong₂ 
        (λ v' w' → DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Add v' w'))) 
          (correctV v) (correctV w) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) 
        (DSK.Add v w))
    ∎ 

  correctP (DSK.Let p q) j m =
    begin
      dskP (cpskP (DSK.Let p q) j m)
    ≡⟨ correctP p (CPS.JCons kq j) m ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ (CPS.JCons kq j)) p)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Let p q'))
    ≡⟨ cong (λ q'' →  DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Let p q''))) q'≡q ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Let p q))
    ∎
    where
      kq = CPS.KFun (λ v → cpskP (q v) CPS.JVar CPS.MVar)
      q' = λ x → dskP (cpskP (q x) CPS.JVar CPS.MVar)
      q'≡q = extensionality λ x → correctP (q x) CPS.JVar CPS.MVar

  correctP (DSK.Handle d p r q) j m =
    begin
      dskP (cpskP (DSK.Handle d p r q) j m)
    ≡⟨ correctP p CPS.JNil
      (CPS.MCons 
          j
          (cpskDepth d)
          (CPS.KFun (λ v → cpskP (r v) CPS.JVar CPS.MVar))
          (CPS.HFun (λ v r → cpskP (q v r) CPS.JVar CPS.MVar)) m) ⟩
      DSK.plugM (dskM m)
        (DSK.plug (dskJ j)
         (DSK.Handle (dskDepth (cpskDepth d)) p
          (λ x → dskP (cpskP (r x) CPS.JVar CPS.MVar))
          (λ v r → dskP (cpskP (q v r) CPS.JVar CPS.MVar))))
    ≡⟨ cong (λ d →  DSK.plugM (dskM m)
        (DSK.plug (dskJ j)
         (DSK.Handle d p
          (λ x → dskP (cpskP (r x) CPS.JVar CPS.MVar))
          (λ v r → dskP (cpskP (q v r) CPS.JVar CPS.MVar))))) (correctDepth d) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Handle d p r' q'))
    ≡⟨ cong₂ (λ r'' q'' → DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Handle d p r'' q''))) r'≡r q'≡q ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Handle d p r q))
    ∎
    where
      r' = λ z → dskP (cpskP (r z) CPS.JVar CPS.MVar)
      r'≡r = extensionality λ v → correctP (r v) CPS.JVar CPS.MVar
      q' = λ v r → dskP (cpskP (q v r) CPS.JVar CPS.MVar)
      q'≡q = extensionality λ v 
              → extensionality λ r 
                → correctP (q v r) CPS.JVar CPS.MVar

  correctP (DSK.Op v) j m = 
    begin
      dskP (cpskP (DSK.Op v) j m)
    ≡⟨ refl ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op (dskV (cpskV v))))
    ≡⟨ cong (λ w → DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op w))) (correctV v) ⟩
      DSK.plugM (dskM m) (DSK.plug (dskJ j) (DSK.Op v))
    ∎

left-inverse : {var : Set} 
             → (p : DSK.comp[ var ])
             → dskP (cpsk p) ≡ p 
left-inverse p = correctP p CPS.JVar CPS.MVar
