module DSK where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Terms
data Depth : Set where
  shallow : Depth
  deep    : Depth

interleaved mutual
  data value[_] (var : Set) : Set
  data comp[_]  (var : Set) : Set

  data value[_] where
    -- x
    Var : (x : var) → value[ var ]
    -- n
    Num : (n : ℕ) → value[ var ]
    -- λx. P
    Fun : (f : var → comp[ var ]) → value[ var ]

  data comp[_] where
    -- return V
    Return : (v : value[ var ]) → comp[ var ] 
    -- V W 
    App : (v : value[ var ]) → (w : value[ var ]) → comp[ var ]
    -- V + W 
    Add : (v : value[ var ]) → (w : value[ var ]) → comp[ var ]
    -- let x = P in Q
    Let : (p : comp[ var ]) 
        → (q : var → comp[ var ])
        → comp[ var ]
    -- handleᵈ P with {x → Qret ; x, k → Qop}
    Handle : (d : Depth)
           → (p : comp[ var ])
           → (Qret : var → comp[ var ])
           → (Qop  : var → var → comp[ var ])
           → comp[ var ]
    -- op V 
    Op : (v : value[ var ]) → comp[ var ] 

-- Evaluation context
--- Pure Context
data PCtx[_] (var : Set) : Set where
  -- [] 
  FHole : PCtx[ var ] 
  -- F[ let x = [] in P ] 
  FLet : (f : PCtx[ var ])
       → (p : var → comp[ var ])
       → PCtx[ var ]

--- Meta Context
data MCtx[_] (var : Set) : Set where
  -- []
  MHole : MCtx[ var ]
  -- G[ F[ handleᵈ [] with {x → R; x, k → Q} ] ]
  MHandle : (g : MCtx[ var ])
          → (f : PCtx[ var ])
          → (d  : Depth)
          → (Qret : var → comp[ var ])
          → (Qop  : var → var → comp[ var ])
          → MCtx[ var ]

-- Plug
plug : {var : Set} → (f : PCtx[ var ]) → (p : comp[ var ]) → comp[ var ]
plug FHole p = p
plug (FLet f q) p = plug f (Let p q)

plugM : {var : Set} → (m : MCtx[ var ]) → (p : comp[ var ]) → comp[ var ] 
plugM MHole p = p
plugM (MHandle g f d Qret Qop) p = plugM g (plug f (Handle d p Qret Qop))

-- Substitution relation P[V/x]
interleaved mutual
  data SubstV {var : Set} : (var → value[ var ]) → value[ var ] → value[ var ] → Set
  data Subst  {var : Set} : (var →  comp[ var ]) → value[ var ] →  comp[ var ] → Set

  data SubstV where
    -- (x)[v/x] = v
    sVar= : {v : value[ var ]}
          → SubstV (λ x → Var x) v v 
    -- (x)[v/y] = x
    sVar≠ : {v : value[ var ]} {x : var}
          → SubstV (λ _ → Var x) v (Var x) 
    -- (n)[v/x] = n 
    sNum  : {v : value[ var ]} {n : ℕ}
          → SubstV (λ _ → Num n) v (Num n)
    -- (λx. P)[v/y] = λx. (P[v/y])
    sFun  : {v  : value[ var ]}
          → {p  : var → var → comp[ var ]}
          → {p' : var → comp[ var ]}
          → ((x : var) → Subst (λ y → (p y) x) v (p' x))
          → SubstV (λ y → Fun (p y)) v (Fun p')
    
  data Subst where
    -- (return v)[w/x] = return (v[w/x])
    sReturn : {v  : var → value[ var ]}
            → {w  : value[ var ]}
            → {v' : value[ var ]}
            → SubstV v w v'
            → Subst (λ x → Return (v x)) w (Return v')
    -- (v₁ v₂)[w/x] = (v₁[w/x]) (v₂[w/x])
    sApp : {v₁  : var → value[ var ]}
         → {v₂  : var → value[ var ]}
         → {v₁' : value[ var ]}
         → {v₂' : value[ var ]}
         → {w : value[ var ]}
         → SubstV v₁ w v₁'
         → SubstV v₂ w v₂'
         → Subst (λ x → App (v₁ x) (v₂ x)) w (App v₁' v₂')
    -- (v₁ + v₂)[w/x] = (v₁[w/x]) + (v₂[w/x])
    sAdd : {v₁  : var → value[ var ]}
         → {v₂  : var → value[ var ]}
         → {v₁' : value[ var ]}
         → {v₂' : value[ var ]}
         → {w : value[ var ]}
         → SubstV v₁ w v₁'
         → SubstV v₂ w v₂'
         → Subst (λ x → Add (v₁ x) (v₂ x)) w (Add v₁' v₂')
    -- (let x = P in Q)[v/y] = let x = P[v/y] in Q[v/y]
    sLet : {v  : value[ var ]}
         → {p  : var → comp[ var ]}
         → {q  : var → var → comp[ var ]}
         → {p' : comp[ var ]}
         → {q' : var → comp[ var ]}
         → Subst p v p'
         → ((x : var) → Subst (λ y → (q y) x) v (q' x))
         → Subst (λ y → Let (p y) (q y)) v (Let p' q')
    -- (handleᵈ P with {x → Qret; x, k → Qop})[v/y] = handleᵈ P[v/y] with {x → Qret[v/y]; x, k → Qop[v/y]}
    sHandle : {v  : value[ var ]}
            → {d  : Depth}
            → {p  : var → comp[ var ]}
            → {Qret : var → var → comp[ var ]}
            → {Qop  : var → var → var → comp[ var ]}
            → {p' : comp[ var ]}
            → {Qret' : var → comp[ var ]}
            → {Qop'  : var → var → comp[ var ]}
            → Subst p v p'
            → ((x : var) → Subst (λ y → (Qret y) x) v (Qret' x))
            → ((x : var) (k : var) → Subst (λ y → (Qop y) x k) v (Qop' x k))
            → Subst (λ y → Handle d (p y) (Qret y) (Qop y)) v (Handle d p' Qret' Qop')
    -- (op v)[w/x] = op (v[w/x])
    sOp : {v    : var → value[ var ]}
        → {v' w : value[ var ]}
        → SubstV v w v'
        → Subst (λ x → Op (v x)) w (Op v')

data Subst2 {var : Set} :
  (var → var → comp[ var ]) → value[ var ] → value[ var ] → 
  comp[ var ] → Set where

  sSubst2 : {p   : var → var → comp[ var ]}
          → {v w : value[ var ]}
          → {p'  : var → comp[ var ]}
          → {p'' : comp[ var ]}
          → ((y : var) → Subst (λ x → p x y) v (p' y))
          → Subst p' w p''
          → Subst2 p v w p'' 
  

-- Reduction relations
interleaved mutual
  data ReduceV {var : Set} : value[ var ] → value[ var ] → Set
  data Reduce  {var : Set} :  comp[ var ] →  comp[ var ] → Set 
  
  data ReduceV where
    -- λx. V x  → V
    REtaV : {v : value[ var ]}
          → ReduceV (Fun (λ x → App v (Var x))) v
    
    -- congruence rule 
    RFun  : {p p' : var → comp[ var ]}
          → ((x : var) → Reduce (p x) (p' x))
          → ReduceV (Fun p) (Fun p')
    
    RId : {v : value[ var ]}
        → ReduceV v v
    RTrans : (u v w : value[ var ])
        → ReduceV u v
        → ReduceV v w
        → ReduceV u w 

  data Reduce where
    -- (λx. P) V → P[V/x]
    RBetaV : {p   : var → comp[ var ]}
           → {v   : value[ var ]}
           → {p'  : comp[ var ]}
           → (sub : Subst p v p')
           → Reduce (App (Fun p) v) p'
    -- let x = return V in P → P[V/x]
    RBetaLet : {p   : var → comp[ var ]}
             → {v   : value[ var ]}
             → {p'  : comp[ var ]}
             → (sub : Subst p v p')
             → Reduce (Let (Return v) p) p'
    -- let x = P in return x → P 
    REtaLet : {p : comp[ var ]}
            → Reduce (Let p (λ x → Return (Var x))) p
    -- let y = (let x = P in Q) in R → let x = P in let y = Q in R
    RAssoc : {p   : comp[ var ]}
           → {q r : var → comp[ var ]}
           → Reduce (Let (Let p q) r) 
                    (Let p (λ x → Let (q x) r))
    -- n₁ + n₂ → return n 
    RDelta+ : {n₁ n₂ : ℕ}
            → Reduce (Add (Num n₁) (Num n₂)) (Return (Num (n₁ + n₂)))
    -- (handleᵈ return V with {x → Qret; x, k → Qop}) → Qret[V/x]
    RHandleRet : {v : value[ var ]}
               → {d : Depth}
               → {Qret  : var → comp[ var ]}
               → {Qret' : comp[ var ]}
               → {Qop   : var → var → comp[ var ]}
               → (sub   : Subst Qret v Qret')
               → Reduce (Handle d (Return v) Qret Qop) Qret'
    -- (handleD F[op V] with {x → Qret; x, k → Qop}) → Qop[V/x, (λy. handle F[return y] with {x → Qret; x, k → Qop})/k]
    RHandleOpD  : {Qret : var → comp[ var ]}
                → {Qop  : var → var → comp[ var ]}
                → {f    : PCtx[ var ]}
                → {v    : value[ var ]}
                → {Qop' : comp[ var ]}
                → (sub  : Subst2 Qop v (Fun (λ y → Handle deep (plug f (Return (Var y))) Qret Qop)) Qop')
                → Reduce (Handle deep (plug f (Op v)) Qret Qop) Qop'
    -- (handleS F[op V] with {x → Qret; x, k → Qop}) → Qop[V/x, (λy. F[return y])/k]
    RHandleOpS  : {Qret : var → comp[ var ]}
                → {Qop  : var → var → comp[ var ]}
                → {f    : PCtx[ var ]}
                → {v    : value[ var ]}
                → {Qop' : comp[ var ]}
                → (sub  : Subst2 Qop v (Fun (λ y → (plug f (Return (Var y))))) Qop')
                → Reduce (Handle shallow (plug f (Op v)) Qret Qop) Qop'
    

    -- congruence rules
    RReturn  : {v v' : value[ var ]}
             → ReduceV v v'
             → Reduce (Return v) (Return v')
    RApp₁    : {v v' w : value[ var ]}
             → ReduceV v v'
             → Reduce (App v w) (App v' w)
    RApp₂    : {v w w' : value[ var ]}
             → ReduceV w w'
             → Reduce (App v w) (App v w')
    RAdd₁    : {v v' w : value[ var ]}
             → ReduceV v v'
             → Reduce (Add v w) (Add v' w)
    RAdd₂    : {v w w' : value[ var ]}
             → ReduceV w w'
             → Reduce (Add v w) (Add v w')
    RLet₁    : {p p' : comp[ var ]}
             → {q : var → comp[ var ]}
             → Reduce p p'
             → Reduce (Let p q) (Let p' q)
    RLet₂    : {p : comp[ var ]}
             → {q q' : var → comp[ var ]}
             → ((x : var) → Reduce (q x) (q' x))
             → Reduce (Let p q) (Let p q')
    RHandle₁ : {d : Depth}
             → {p p' : comp[ var ]}
             → {r : var → comp[ var ]}
             → {q : var → var → comp[ var ]}
             → Reduce p p'
             → Reduce (Handle d p r q) (Handle d p' r q)
    RHandle₂ : {d : Depth}
             → {p : comp[ var ]}
             → {r r' : var → comp[ var ]}
             → {q : var → var → comp[ var ]}
             → ((x : var) → Reduce (r x) (r' x))
             → Reduce (Handle d p r q) (Handle d p r' q)
    RHandle₃ : {d : Depth}
             → {p : comp[ var ]}
             → {r : var → comp[ var ]}
             → {q q' : var → var → comp[ var ]}
             → ((x k : var) → Reduce (q x k) (q' x k))
             → Reduce (Handle d p r q) (Handle d p r q')
    ROp      : {v v' : value[ var ]}
             → ReduceV v v'
             → Reduce (Op v) (Op v')

    RId : {p : comp[ var ]}
        → Reduce p p
    RTrans : (p q r : comp[ var ])
        → Reduce p q
        → Reduce q r
        → Reduce p r

-- equational reasoning
module Reasoning {var : Set} where

  infix  1 begin_
  infixr 2 _⟶⟨_⟩_ _≡⟨_⟩_
  infix  3 _∎

  begin_ : {p q : comp[ var ]} → Reduce p q → Reduce p q
  begin_ reds = reds

  _⟶⟨_⟩_ : (p {q r} : comp[ var ]) → Reduce p q → Reduce q r → Reduce p r
  p ⟶⟨ red ⟩ reds = RTrans p _ _ red reds

  _≡⟨_⟩_ : (p {q r} : comp[ var ]) → p ≡ q → Reduce q r → Reduce p r
  _≡⟨_⟩_ p {q} {r} refl reds = reds

  _∎ : (p : comp[ var ]) → Reduce p p
  p ∎ = RId
