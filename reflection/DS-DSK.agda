module DS-DSK where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DS
import DSK 

knDepth : DS.Depth → DSK.Depth
knDepth DS.shallow = DSK.shallow
knDepth DS.deep = DSK.deep

interleaved mutual
  knV  : {var : Set}
        → (v : DS.value[ var ])
        → DSK.value[ var ]
  knNV : {var : Set}
        → (p : DS.nonvalue[ var ])
        → DSK.comp[ var ] 
  kn   : {var : Set}
        → (m : DS.term[ var ])
        → DSK.comp[ var ]
  
  -- Value translation ▶
  --- x▶ = x
  knV (DS.Var x) = DSK.Var x
  --- n▶ = n
  knV (DS.Num n) = DSK.Num n
  --- (λx. M)▶ = λx. (M▷)
  knV (DS.Fun f) = DSK.Fun λ x → kn (f x)

  -- Term translation ▷
  -- (V W)▷ = V▶ W▶
  knNV (DS.App (DS.Val v) (DS.Val w)) = DSK.App (knV v) (knV w)
  -- (V P)▷ = let y = P▷ in V▶ y
  knNV (DS.App (DS.Val v) (DS.NonVal p)) = DSK.Let (knNV p) λ y → DSK.App (knV v) (DSK.Var y)
  -- (P V)▷ = let x = P▷ in x V▶
  knNV (DS.App (DS.NonVal p) (DS.Val v)) = DSK.Let (knNV p) λ x → DSK.App (DSK.Var x) (knV v)
  -- (P Q)▷ = let x = P▷ in let y = Q▷ in x y
  knNV (DS.App (DS.NonVal p) (DS.NonVal q)) = DSK.Let (knNV p) λ x → DSK.Let (knNV q) λ y → DSK.App (DSK.Var x) (DSK.Var y)
  -- (V + W)▷ = V▶ + W▶
  knNV (DS.Add (DS.Val v) (DS.Val w)) = DSK.Add (knV v) (knV w)
  -- (V + P)▷ = let y = P▷ in V▶ + y
  knNV (DS.Add (DS.Val v) (DS.NonVal p)) = DSK.Let (knNV p) λ y → DSK.Add (knV v) (DSK.Var y)
  -- (P + V)▷ = let x = P▷ in x + V▶
  knNV (DS.Add (DS.NonVal p) (DS.Val v)) = DSK.Let (knNV p) λ x → DSK.Add (DSK.Var x) (knV v)
  -- (P + Q)▷ = let x = P▷ in let y = Q▷ in x + y
  knNV (DS.Add (DS.NonVal p) (DS.NonVal q)) = DSK.Let (knNV p) λ x → DSK.Let (knNV q) λ y → DSK.Add (DSK.Var x) (DSK.Var y)
  -- (let x = M in N)▷ = (let x = M▷ in N▷)
  knNV (DS.Let m n) = DSK.Let (kn m) λ x → kn (n x)
  -- (handleᵈ M with {x → Mret; x, k → Mop})▷ = handleᵈ M▷ with {x → Mret▷; x, k → Mop▷}
  knNV (DS.Handle d m Nret Nop) = DSK.Handle (knDepth d) (kn m) (λ x → kn (Nret x)) λ x k → kn (Nop x k)
  -- (Op V)▷ = Op V▶
  knNV (DS.Op (DS.Val v)) = DSK.Op (knV v)
  -- (Op P)▷ = (let x = P▷ in Op x)
  knNV (DS.Op (DS.NonVal p)) = DSK.Let (knNV p) λ x → DSK.Op (DSK.Var x)

  kn (DS.Val v) = DSK.Return (knV v)
  kn (DS.NonVal p) = knNV p

-- Pure context translation ▷▷
knF : {var : Set} → DS.PCtx[ var ] → DSK.PCtx[ var ]
-- []▷▷ = []
knF DS.FHole = DSK.FHole
-- F[let [] in M]▷▷ = F▷▷[let [] in M▷]
knF (DS.FLet f m) = DSK.FLet (knF f) λ x → kn (m x)
