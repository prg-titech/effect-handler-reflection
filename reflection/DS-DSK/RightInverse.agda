module DS-DSK.RightInverse where

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning

import DS 
import DSK
open import DS-DSK
open import DSK-DS
open import Extensionality

correctDepth : {d : DSK.Depth} → knDepth (embDepth d) ≡ d
correctDepth {DSK.shallow} = refl
correctDepth {DSK.deep} = refl

interleaved mutual
  -- (P◁)▷ ≡ p
  correctP  : {var : Set}
            → (p : DSK.comp[ var ])
            → kn (embP p) ≡ p 
  -- (V◀)▶ ≡ V 
  correctV  : {var : Set}
            → (v : DSK.value[ var ])
            → knV (embV v) ≡ v
  
  correctP (DSK.Return v) =
    begin
      kn (embP (DSK.Return v))
    ≡⟨ refl ⟩
      DSK.Return (knV (embV v))
    ≡⟨ cong DSK.Return (correctV v) ⟩
      DSK.Return v
    ∎
  correctP (DSK.App v w) =
    begin
      kn (embP (DSK.App v w))
    ≡⟨ refl ⟩
      DSK.App (knV (embV v)) (knV (embV w))
    ≡⟨ cong₂ (λ v' w' → DSK.App v' w') (correctV v) (correctV w) ⟩
      DSK.App v w
    ∎
  correctP (DSK.Add v w) =
    begin
      kn (embP (DSK.Add v w))
    ≡⟨ refl ⟩
      DSK.Add (knV (embV v)) (knV (embV w))
    ≡⟨ cong₂ (λ v' w' → DSK.Add v' w') (correctV v) (correctV w) ⟩
      DSK.Add v w
    ∎
  correctP (DSK.Let p q) =
    begin
      kn (embP (DSK.Let p q))
    ≡⟨ refl ⟩
      DSK.Let (kn (embP p)) (λ x → kn (embP (q x)))
    ≡⟨ cong (λ p → DSK.Let p λ v → kn (embP (q v))) (correctP p) ⟩
      DSK.Let p (λ v → kn (embP (q v)))
    ≡⟨ cong (DSK.Let p) (extensionality (λ x → correctP (q x))) ⟩
      DSK.Let p q
    ∎
  correctP (DSK.Handle d p Qret Qop) = 
    begin
      kn (embP (DSK.Handle d p Qret Qop))
    ≡⟨ refl ⟩
      DSK.Handle (knDepth (embDepth d)) (kn (embP p))
        (λ x → kn (embP (Qret x))) (λ x k → kn (embP (Qop x k)))
    ≡⟨ cong₂ (λ d' p' → DSK.Handle d' p' (λ v → kn (embP (Qret v))) λ v v₁ → kn (embP (Qop v v₁))) correctDepth (correctP p) ⟩
      DSK.Handle d p (λ v → kn (embP (Qret v)))
        (λ v v₁ → kn (embP (Qop v v₁)))
    ≡⟨ cong₂ (DSK.Handle d p) (extensionality (λ x → correctP (Qret x))) (extensionality λ x → extensionality λ k → correctP (Qop x k)) ⟩
      DSK.Handle d p Qret Qop
    ∎
  correctP (DSK.Op v) =
    begin
      kn (embP (DSK.Op v))
    ≡⟨ refl ⟩
      DSK.Op (knV (embV v))
    ≡⟨ cong DSK.Op (correctV v) ⟩
      DSK.Op v
    ∎

  correctV (DSK.Var x) = refl
  correctV (DSK.Num n) = refl
  correctV (DSK.Fun f) = cong DSK.Fun (extensionality λ x → correctP (f x))
