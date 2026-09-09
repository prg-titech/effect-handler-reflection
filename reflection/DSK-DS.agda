module DSK-DS where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import DS
import DSK 

embDepth : DSK.Depth → DS.Depth
embDepth DSK.shallow = DS.shallow
embDepth DSK.deep = DS.deep

interleaved mutual
  embV : {var : Set} → DSK.value[ var ] → DS.value[ var ]
  embP : {var : Set} → DSK.comp[ var ] → DS.term[ var ]

  embV (DSK.Var x) = DS.Var x
  embV (DSK.Num n) = DS.Num n
  embV (DSK.Fun f) = DS.Fun λ x → embP (f x)

  embP (DSK.Return v) = DS.Val (embV v)
  embP (DSK.App v w) = DS.NonVal (DS.App (DS.Val (embV v)) (DS.Val (embV w)))
  embP (DSK.Add v w) = DS.NonVal (DS.Add (DS.Val (embV v)) (DS.Val (embV w)))
  embP (DSK.Let p q) = DS.NonVal (DS.Let (embP p) λ x → embP (q x))
  embP (DSK.Handle d p Qret Qop) = DS.NonVal (DS.Handle (embDepth d) (embP p) (λ x → embP (Qret x)) λ x k → embP (Qop x k))
  embP (DSK.Op v) = DS.NonVal (DS.Op (DS.Val (embV v)))

embF : {var : Set} → DSK.PCtx[ var ] → DS.PCtx[ var ]
embF DSK.FHole = DS.FHole
embF (DSK.FLet f p) = DS.FLet (embF f) (λ x → embP (p x))
