module DSK-DS where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DS
import DSK 

embDepth : DSK.Depth → DS.Depth
embDepth DSK.shallow = DS.shallow
embDepth DSK.deep = DS.deep

-- Embedding
interleaved mutual
  -- Value embedding ◀
  embV : {var : Set} → DSK.value[ var ] → DS.value[ var ]
  -- Computation embedding ◁
  embP : {var : Set} → DSK.comp[ var ] → DS.term[ var ]

  -- x◀ = x
  embV (DSK.Var x) = DS.Var x
  -- n◀ = n
  embV (DSK.Num n) = DS.Num n
  -- (λx. P)◀ = λx. (P◁)
  embV (DSK.Fun f) = DS.Fun λ x → embP (f x)

  -- (return V)◁ = V◀
  embP (DSK.Return v) = DS.Val (embV v)
  -- (V W)◁ = (V◀) (W◀) 
  embP (DSK.App v w) = DS.NonVal (DS.App (DS.Val (embV v)) (DS.Val (embV w)))
  -- (V + W)◁ = (V◀) + (W◀)
  embP (DSK.Add v w) = DS.NonVal (DS.Add (DS.Val (embV v)) (DS.Val (embV w)))
  -- (let x = P in Q)◁ = let x = (P◁) in (Q◁)
  embP (DSK.Let p q) = DS.NonVal (DS.Let (embP p) λ x → embP (q x))
  -- (handleᵈ P with {x → Qret; x, k → Qop})◁ = (handleᵈ (P◁) with {x → (Qret◁); x, k → (Qop◁)})
  embP (DSK.Handle d p Qret Qop) = DS.NonVal (DS.Handle (embDepth d) (embP p) (λ x → embP (Qret x)) λ x k → embP (Qop x k))
  -- (op V)◁ = op (V◀)
  embP (DSK.Op v) = DS.NonVal (DS.Op (DS.Val (embV v)))

-- Pure context embedding ◁◁ 
embF : {var : Set} → DSK.PCtx[ var ] → DS.PCtx[ var ]
-- []◁◁ = []
embF DSK.FHole = DS.FHole
-- (F[let [] in P])◁◁ = F◁◁[let [] in P◁]
embF (DSK.FLet f p) = DS.FLet (embF f) (λ x → embP (p x))
