module DS-DSK.LeftPostInverse where

open import Relation.Binary.PropositionalEquality

import DS 
import DSK
open import DS-DSK
open import DSK-DS
open import Extensionality

correctDepth : {d : DS.Depth} → embDepth (knDepth d) ≡ d
correctDepth {DS.shallow} = refl
correctDepth {DS.deep} = refl

-- V →v* W implies V →* W
reduce-Val : {var : Set}
            → {v w : DS.value[ var ]}
            → DS.ReduceV v w
            → DS.Reduce (DS.Val v) (DS.Val w)
reduce-Val r = DS.RVal r

interleaved mutual
  -- M →* (M▷)◁
  correctM  : {var : Set} 
            → (m : DS.term[ var ])
            → DS.Reduce m (embP (kn m))
  -- V →v* (V▶)◀
  correctV  : {var : Set} 
            → (v : DS.value[ var ])
            → DS.ReduceV v (embV (knV v))
  -- P →* (P▷)◁
  correctNV  : {var : Set} 
             → (p : DS.nonvalue[ var ])
             → DS.Reduce (DS.NonVal p) (embP (knNV p))
  
  correctM (DS.Val v) = reduce-Val (correctV v)
  correctM (DS.NonVal p) = correctNV p

  correctV (DS.Var x) = DS.RId
  correctV (DS.Num n) = DS.RId
  correctV (DS.Fun f) = DS.RFun λ x → correctM (f x)

  correctNV (DS.App (DS.Val v) (DS.Val w)) =
    begin
      DS.NonVal (DS.App (DS.Val v) (DS.Val w))
    ⟶⟨ DS.RNonVal (DS.RApp₁ (DS.RVal (correctV v))) ⟩
      DS.NonVal (DS.App (DS.Val (embV (knV v))) (DS.Val w))
    ⟶⟨ DS.RNonVal (DS.RApp₂ (DS.RVal (correctV w))) ⟩
      DS.NonVal
        (DS.App (DS.Val (embV (knV v))) (DS.Val (embV (knV w))))
    ≡⟨ refl ⟩
      embP (knNV (DS.App (DS.Val v) (DS.Val w)))
    ∎
    where open DS.Reasoning
  correctNV (DS.App (DS.Val v) (DS.NonVal p)) =
    begin
      DS.NonVal (DS.App (DS.Val v) (DS.NonVal p)) 
    ⟶⟨ DS.RNonVal DS.RLetApp2 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.App (DS.Val v) (DS.Val (DS.Var x)))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.App (DS.Val v) (DS.Val (DS.Var x)))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ λ x → DS.RNonVal (DS.RApp₁ (DS.RVal (correctV v)))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.App (DS.Val (embV (knV v))) (DS.Val (DS.Var x)))))
    ≡⟨ refl ⟩
      embP (knNV (DS.App (DS.Val v) (DS.NonVal p)))
    ∎
    where open DS.Reasoning
  correctNV (DS.App (DS.NonVal p) (DS.Val v)) =
    begin
      DS.NonVal (DS.App (DS.NonVal p) (DS.Val v)) 
    ⟶⟨ DS.RNonVal DS.RLetApp1 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.Val v))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.Val v))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ (λ x → DS.RNonVal (DS.RApp₂ (DS.RVal (correctV v))))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x →
            DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.Val (embV (knV v))))))
    ≡⟨ refl ⟩
      embP (knNV (DS.App (DS.NonVal p) (DS.Val v)))
    ∎
    where open DS.Reasoning
  correctNV (DS.App (DS.NonVal p) (DS.NonVal q)) =
    begin
      DS.NonVal (DS.App (DS.NonVal p) (DS.NonVal q)) 
    ⟶⟨ DS.RNonVal DS.RLetApp1 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.NonVal q))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.NonVal q))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ (λ x → DS.RNonVal DS.RLetApp2)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ z →
            DS.NonVal
            (DS.Let (DS.NonVal q)
             (λ x →
                DS.NonVal (DS.App (DS.Val (DS.Var z)) (DS.Val (DS.Var x)))))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ λ x → DS.RNonVal (DS.RLet₁ (correctNV q))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x →
            DS.NonVal
            (DS.Let (embP (knNV q))
             (λ x₁ →
                DS.NonVal (DS.App (DS.Val (DS.Var x)) (DS.Val (DS.Var x₁)))))))
    ≡⟨ refl ⟩
      embP (knNV (DS.App (DS.NonVal p) (DS.NonVal q)))
    ∎
    where open DS.Reasoning
  
  correctNV (DS.Add (DS.Val v) (DS.Val w)) =
    begin
      DS.NonVal (DS.Add (DS.Val v) (DS.Val w))
    ⟶⟨ DS.RNonVal (DS.RAdd₁ (DS.RVal (correctV v))) ⟩
      DS.NonVal (DS.Add (DS.Val (embV (knV v))) (DS.Val w))
    ⟶⟨ DS.RNonVal (DS.RAdd₂ (DS.RVal (correctV w))) ⟩
      DS.NonVal
        (DS.Add (DS.Val (embV (knV v))) (DS.Val (embV (knV w))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Add (DS.Val v) (DS.Val w)))
    ∎
    where open DS.Reasoning
  correctNV (DS.Add (DS.Val v) (DS.NonVal p)) =
    begin
      DS.NonVal (DS.Add (DS.Val v) (DS.NonVal p)) 
    ⟶⟨ DS.RNonVal DS.RLetAdd2 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.Add (DS.Val v) (DS.Val (DS.Var x)))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.Add (DS.Val v) (DS.Val (DS.Var x)))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ λ x → DS.RNonVal (DS.RAdd₁ (DS.RVal (correctV v)))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.Add (DS.Val (embV (knV v))) (DS.Val (DS.Var x)))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Add (DS.Val v) (DS.NonVal p)))
    ∎
    where open DS.Reasoning
  correctNV (DS.Add (DS.NonVal p) (DS.Val v)) =
    begin
      DS.NonVal (DS.Add (DS.NonVal p) (DS.Val v)) 
    ⟶⟨ DS.RNonVal DS.RLetAdd1 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.Val v))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.Val v))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ (λ x → DS.RNonVal (DS.RAdd₂ (DS.RVal (correctV v))))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x →
            DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.Val (embV (knV v))))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Add (DS.NonVal p) (DS.Val v)))
    ∎
    where open DS.Reasoning
  correctNV (DS.Add (DS.NonVal p) (DS.NonVal q)) =
    begin
      DS.NonVal (DS.Add (DS.NonVal p) (DS.NonVal q)) 
    ⟶⟨ DS.RNonVal DS.RLetAdd1 ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.NonVal q))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.NonVal q))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ (λ x → DS.RNonVal DS.RLetAdd2)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ z →
            DS.NonVal
            (DS.Let (DS.NonVal q)
             (λ x →
                DS.NonVal (DS.Add (DS.Val (DS.Var z)) (DS.Val (DS.Var x)))))))
    ⟶⟨ DS.RNonVal (DS.RLet₂ λ x → DS.RNonVal (DS.RLet₁ (correctNV q))) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x →
            DS.NonVal
            (DS.Let (embP (knNV q))
             (λ x₁ →
                DS.NonVal (DS.Add (DS.Val (DS.Var x)) (DS.Val (DS.Var x₁)))))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Add (DS.NonVal p) (DS.NonVal q)))
    ∎
    where open DS.Reasoning

  correctNV (DS.Let m n) =
    begin
      DS.NonVal (DS.Let m n) 
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctM m)) ⟩
      DS.NonVal (DS.Let (embP (kn m)) n)
    ⟶⟨ DS.RNonVal (DS.RLet₂ λ x → correctM (n x)) ⟩
      DS.NonVal (DS.Let (embP (kn m)) (λ x → embP (kn (n x))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Let m n))
    ∎
    where open DS.Reasoning
  correctNV (DS.Handle d m Nret Nop) = 
    begin
      DS.NonVal (DS.Handle d m Nret Nop) 
    ≡⟨ cong (λ d → DS.NonVal (DS.Handle d m Nret Nop)) (sym correctDepth) ⟩
      DS.NonVal (DS.Handle (embDepth (knDepth d)) m Nret Nop)
    ⟶⟨ DS.RNonVal (DS.RHandle₁ (correctM m)) ⟩
      DS.NonVal
        (DS.Handle (embDepth (knDepth d)) (embP (kn m)) Nret Nop)
    ⟶⟨ DS.RNonVal (DS.RHandle₂ λ x → (correctM (Nret x))) ⟩
      DS.NonVal
        (DS.Handle (embDepth (knDepth d)) (embP (kn m))
         (λ z → embP (kn (Nret z))) Nop)
    ⟶⟨ DS.RNonVal (DS.RHandle₃ λ x k → (correctM (Nop x k))) ⟩
      DS.NonVal
        (DS.Handle (embDepth (knDepth d)) (embP (kn m))
         (λ x → embP (kn (Nret x))) (λ x k → embP (kn (Nop x k))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Handle d m Nret Nop))
    ∎
    where open DS.Reasoning
  correctNV (DS.Op (DS.Val v)) =
    begin
      DS.NonVal (DS.Op (DS.Val v)) 
    ⟶⟨ DS.RNonVal (DS.ROp (DS.RVal (correctV v))) ⟩
      DS.NonVal (DS.Op (DS.Val (embV (knV v))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Op (DS.Val v)))
    ∎
    where open DS.Reasoning
  correctNV (DS.Op (DS.NonVal p)) =
    begin
      DS.NonVal (DS.Op (DS.NonVal p)) 
    ⟶⟨ DS.RNonVal DS.RLetOp ⟩
      DS.NonVal
        (DS.Let (DS.NonVal p)
         (λ x → DS.NonVal (DS.Op (DS.Val (DS.Var x)))))
    ⟶⟨ DS.RNonVal (DS.RLet₁ (correctNV p)) ⟩
      DS.NonVal
        (DS.Let (embP (knNV p))
         (λ x → DS.NonVal (DS.Op (DS.Val (DS.Var x)))))
    ≡⟨ refl ⟩
      embP (knNV (DS.Op (DS.NonVal p)))
    ∎
    where open DS.Reasoning
