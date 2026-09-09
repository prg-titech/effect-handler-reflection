module DS where
    
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Terms
data Depth : Set where
  shallow : Depth
  deep    : Depth

interleaved mutual
  data value[_] (var : Set) : Set
  data term[_]  (var : Set) : Set
  data nonvalue[_] (var : Set) : Set

  data term[_] where
    Val : (v : value[ var ]) → term[ var ] 
    NonVal : (p : nonvalue[ var ]) → term[ var ] 

  data value[_] where
    -- x
    Var : (x : var) → value[ var ]
    -- n
    Num : (n : ℕ) → value[ var ]
    -- λx. M
    Fun : (f : var → term[ var ]) → value[ var ]

  data nonvalue[_] where
    -- M N
    App : (m : term[ var ]) → (n : term[ var ]) → nonvalue[ var ]
    -- M + N
    Add : (m : term[ var ]) → (n : term[ var ]) → nonvalue[ var ]
    -- let x = M in N
    Let : (m : term[ var ]) 
        → (n : var → term[ var ])
        → nonvalue[ var ]
    -- handleᵈ M with {x → Nret ; x, k → Nop}
    Handle : (d : Depth)
           → (m : term[ var ])
           → (Nret : var → term[ var ])
           → (Nop  : var → var → term[ var ])
           → nonvalue[ var ]
    -- op M
    Op : (m : term[ var ]) → nonvalue[ var ] 

-- Evaluation context
--- Pure context
data PCtx[_] (var : Set) : Set where
  -- [] 
  FHole : PCtx[ var ]
  -- F[let x = [] in M]
  FLet  : (f : PCtx[ var ])
        → (m : var → term[ var ])
        → PCtx[ var ] 

--- Meta Context
data MCtx[_] (var : Set) : Set where
  -- []
  MHole : MCtx[ var ]
  -- G[ F[ handleᵈ [] with {x → Mret; x, k → Mop} ] ]
  MHandle : (g : MCtx[ var ])
          → (f : PCtx[ var ])
          → (d  : Depth)
          → (Mret : var → term[ var ])
          → (Mop  : var → var → term[ var ])
          → MCtx[ var ]

-- Plug 
plug : {var : Set} → (f : PCtx[ var ]) → (p : term[ var ]) → term[ var ]
plug FHole m = m
plug (FLet f n) m = plug f (NonVal (Let m n))

plugM : {var : Set} → (m : MCtx[ var ]) → (p : term[ var ]) → term[ var ] 
plugM MHole m = m
plugM (MHandle g f d Nret Nop) m = plugM g (plug f (NonVal (Handle d m Nret Nop)))

-- Substitution relation M[V/x]
interleaved mutual
  data Subst   {var : Set} : (var → term[ var ]) → value[ var ] → term[ var ] → Set 
  data SubstV  {var : Set} : (var → value[ var ]) → value[ var ] → value[ var ] → Set
  data SubstNV {var : Set} : (var → nonvalue[ var ]) → value[ var ] → nonvalue[ var ] → Set

  data SubstV where 
    -- (x)[v/x] = v
    sVar= : (v : value[ var ])
          → SubstV (λ x → Var x) v v
    -- (x)[v/y] = x
    sVar≠ : {v : value[ var ]} {x : var}
          → SubstV (λ _ → Var x) v (Var x) 
    -- (n)[v/x] = n 
    sNum  : {v : value[ var ]} {n : ℕ}
          → SubstV (λ _ → Num n) v (Num n)
    -- (λx. M)[v/y] = λx. (M[v/y])
    sFun  : {v  : value[ var ]}
          → {m  : var → var → term[ var ]}
          → {m' : var → term[ var ]}
          → ((x : var) → Subst (λ y → (m y) x) v (m' x))
          → SubstV (λ y → Fun (m y)) v (Fun m')

  data SubstNV where 
    -- (M N)[V/x] = (M[V/x]) (N[V/x])
    sApp : {m  : var → term[ var ]}
         → {n  : var → term[ var ]}
         → {m' : term[ var ]}
         → {n' : term[ var ]}
         → {v : value[ var ]}
         → Subst m v m'
         → Subst n v n'
         → SubstNV (λ x → App (m x) (n x)) v (App m' n')
    -- (M + N)[V/x] = (M[V/x]) + (N[V/x])
    sAdd : {m  : var → term[ var ]}
         → {n  : var → term[ var ]}
         → {m' : term[ var ]}
         → {n' : term[ var ]}
         → {v  : value[ var ]}
         → Subst m v m'
         → Subst n v n'
         → SubstNV (λ x → Add (m x) (n x)) v (Add m' n')
    -- (let x = M in N)[V/y] = let x = M[V/y] in N[V/y]
    sLet : {v  : value[ var ]}
         → {m  : var → term[ var ]}
         → {n  : var → var → term[ var ]}
         → {m' : term[ var ]}
         → {n' : var → term[ var ]}
         → Subst m v m'
         → ((x : var) → Subst (λ y → (n y) x) v (n' x))
         → SubstNV (λ y → Let (m y) (n y)) v (Let m' n')
    -- (handleᵈ M with {x → Mret; x, k → Mop})[v/y] = handleᵈ M[v/y] with {x → Mret[v/y]; x, k → Mop[v/y]}
    sHandle : {v  : value[ var ]}
            → {d  : Depth}
            → {m  : var → term[ var ]}
            → {Mret : var → var → term[ var ]}
            → {Mop  : var → var → var → term[ var ]}
            → {m' : term[ var ]}
            → {Mret' : var → term[ var ]}
            → {Mop'  : var → var → term[ var ]}
            → Subst m v m'
            → ((x : var) → Subst (λ y → (Mret y) x) v (Mret' x))
            → ((x : var) (k : var) → Subst (λ y → (Mop y) x k) v (Mop' x k))
            → SubstNV (λ y → Handle d (m y) (Mret y) (Mop y)) v (Handle d m' Mret' Mop')
    -- (op M)[V/x] = op (M[V/x])
    sOp : {m  : var → term[ var ]}
        → {m' : term[ var ]}
        → {v  : value[ var ]}
        → Subst m v m'
        → SubstNV (λ x → Op (m x)) v (Op m')

  data Subst where
    sVal  : {v  : var → value[ var ]}
          → {v' w : value[ var ]}
          → SubstV v w v' 
          → Subst (λ x → Val (v x)) w (Val v')
    sNonVal : {p : var → nonvalue[ var ]}
            → {p' : nonvalue[ var ]}
            → {v : value[ var ]}
            → SubstNV p v p'
            → Subst (λ x → NonVal (p x)) v (NonVal p')

data Subst2 {var : Set} : (var → var → term[ var ]) 
                        → value[ var ] 
                        → value[ var ] 
                        → term[ var ] 
                        → Set where 
  sSubst2 : {m : var → var → term[ var ]}
          → {v w : value[ var ]}
          → {m' : var → term[ var ]}
          → {m'' : term[ var ]}
          → ((y : var) → Subst (λ x → m x y) v (m' y))
          → Subst m' w m'' 
          → Subst2 m v w m''


-- Reduction relations
interleaved mutual
  data Reduce   {var : Set} : term[ var ] → term[ var ] → Set
  data ReduceV  {var : Set} : value[ var ] → value[ var ] → Set
  data ReduceNV {var : Set} : nonvalue[ var ] → term[ var ] → Set

  data Reduce where
    RVal : {v v' : value[ var ]}
         → ReduceV v v'
         → Reduce (Val v) (Val v')
    RNonVal : {p : nonvalue[ var ]}
            → {q : term[ var ]}
            → ReduceNV p q
            → Reduce (NonVal p) q

    RId : {m : term[ var ]}
        → Reduce m m
    RTrans : (m₁ m₂ m₃ : term[ var ])
        → Reduce m₁ m₂
        → Reduce m₂ m₃
        → Reduce m₁ m₃

  data ReduceV where
    -- λx. V x → V
    REtaV : {v : value[ var ]}
          → ReduceV (Fun λ x → NonVal (App (Val v) (Val (Var x)))) v

    -- congruence rule 
    RFun  : {m m' : var → term[ var ]}
          → ((x : var) → Reduce (m x) (m' x))
          → ReduceV (Fun m) (Fun m')
    
    RId : {v : value[ var ]}
        → ReduceV v v
    RTrans : (v₁ v₂ v₃ : value[ var ])
        → ReduceV v₁ v₂
        → ReduceV v₂ v₃
        → ReduceV v₁ v₃

  data ReduceNV where
    -- (λx. M) V → M[V/x]
    RBetaV : {m : var → term[ var ]}
           → {v : value[ var ]}
           → {m' : term[ var ]}
           → (sub : Subst m v m')
           → ReduceNV (App (Val (Fun m)) (Val v)) m'
    -- let x = M in x → M
    REtaLet : {m : term[ var ]}
            → ReduceNV (Let m (λ x → Val (Var x))) m
    -- let x = V in M → M[V/x] 
    RBetaLet  : {v : value[ var ]}
              → {m : var → term[ var ]}
              → {m' : term[ var ]}
              → (sub : Subst m v m')
              → ReduceNV (Let (Val v) m) m'
    -- n₁ + n₂ → n
    RDelta+ : {n₁ n₂ : ℕ}
            → ReduceNV (Add (Val (Num n₁)) (Val (Num n₂))) (Val (Num (n₁ + n₂)))
    -- let y = (let x = L in M) in N
    --  → let x = L in let y = M in N
    RAssoc  : {l   : term[ var ]}
            → {m n : var → term[ var ]}
            → ReduceNV (Let (NonVal (Let l m)) n) 
                     (NonVal (Let l (λ x → NonVal (Let (m x) n))))
    -- P M → let x = P in x M
    RLetApp1  : {p : nonvalue[ var ]}
              → {m : term[ var ]}
              → ReduceNV (App (NonVal p) m)
                       (NonVal (Let (NonVal p) λ x → NonVal (App (Val (Var x)) m)))
    -- V P → let x = P in V x
    RLetApp2  : {v : value[ var ]}
              → {p : nonvalue[ var ]}
              → ReduceNV (App (Val v) (NonVal p)) 
                       (NonVal (Let (NonVal p) λ x → NonVal (App (Val v) (Val (Var x)))))
    -- P + M → let x = P in x + M
    RLetAdd1  : {p : nonvalue[ var ]}
              → {m : term[ var ]}
              → ReduceNV (Add (NonVal p) m)
                   (NonVal (Let (NonVal p) λ x → NonVal (Add (Val (Var x)) m)))
    -- V + P → let x = P in V + x
    RLetAdd2  : {v : value[ var ]}
              → {p : nonvalue[ var ]}
              → ReduceNV (Add (Val v) (NonVal p)) 
                       (NonVal (Let (NonVal p) λ x → NonVal (Add (Val v) (Val (Var x)))))
    -- op P → let x = P in op x
    RLetOp  : {p : nonvalue[ var ]}
            → ReduceNV (Op (NonVal p)) (NonVal (Let (NonVal p) λ x → NonVal (Op (Val (Var x)))))
    -- (handleᵈ V with {x → Mret; x, k → Mop}) → Mret[V/x]
    RHandleRet  : {d : Depth}
                → {v : value[ var ]}
                → {Mret : var → term[ var ]}
                → {Mop  : var → var → term[ var ]}
                → {Mret' : term[ var ]}
                → (sub : Subst Mret v Mret')
                → ReduceNV 
                    (Handle d (Val v) Mret Mop) 
                    Mret'
    -- (handleS F[op V] with {x → Mret; x, k → Mop}) → Mop[V/x, (λy. F[y])/k]
    RHandleOpS  : {f : PCtx[ var ]}
                → {v : value[ var ]}
                → {Mret : var → term[ var ]}
                → {Mop : var → var → term[ var ]}
                → {Mop' : term[ var ]}
                → (sub : Subst2 Mop v (Fun (λ y → plug f (Val (Var y)))) Mop')
                → ReduceNV 
                    (Handle shallow (plug f (NonVal (Op (Val v)))) Mret Mop) 
                    Mop'
    -- (handleD F[op V] with {x → Mret; x, k → Mop}) → Mop[V/x, (λy. handleD F[y] with {x → Mret; x, k → Mop})/k]
    RHandleOpD  : {f : PCtx[ var ]}
                → {v : value[ var ]}
                → {Mret : var → term[ var ]}
                → {Mop : var → var → term[ var ]}
                → {Mop' : term[ var ]}
                → (sub : Subst2 Mop 
                              v (Fun (λ y → NonVal (Handle deep (plug f (Val (Var y))) Mret Mop))) 
                              Mop')
                → ReduceNV 
                    (Handle deep (plug f (NonVal (Op (Val v)))) Mret Mop) 
                    Mop'

    -- congruence rules
    RApp₁ : {m m' n : term[ var ]}
          → Reduce m m' 
          → ReduceNV (App m n) (NonVal (App m' n))
    RApp₂ : {m n n' : term[ var ]}
          → Reduce n n' 
          → ReduceNV (App m n) (NonVal (App m n'))
    RAdd₁ : {m m' n : term[ var ]}
          → Reduce m m' 
          → ReduceNV (Add m n) (NonVal (Add m' n))
    RAdd₂ : {m n n' : term[ var ]}
          → Reduce n n' 
          → ReduceNV (Add m n) (NonVal (Add m n'))
    RLet₁ : {m m' : term[ var ]}
          → {n : var → term[ var ]}
          → Reduce m m' 
          → ReduceNV (Let m n) (NonVal (Let m' n))
    RLet₂ : {m : term[ var ]}
          → {n n' : var → term[ var ]}
          → ((x : var) → Reduce (n x) (n' x)) 
          → ReduceNV (Let m n) (NonVal (Let m n'))
    RHandle₁  : {d : Depth}
              → {m m' : term[ var ]}
              → {Mret : var → term[ var ]}
              → {Mop  : var → var → term[ var ]}
              → Reduce m m' 
              → ReduceNV (Handle d m Mret Mop) (NonVal (Handle d m' Mret Mop))
    RHandle₂  : {d : Depth}
              → {m : term[ var ]}
              → {Mret Mret' : var → term[ var ]}
              → {Mop  : var → var → term[ var ]}
              → ((x : var) → Reduce (Mret x) (Mret' x)) 
              → ReduceNV (Handle d m Mret Mop) (NonVal (Handle d m Mret' Mop))
    RHandle₃  : {d : Depth}
              → {m : term[ var ]}
              → {Mret : var → term[ var ]}
              → {Mop Mop' : var → var → term[ var ]}
              → ((x k : var) → Reduce (Mop x k) (Mop' x k))
              → ReduceNV (Handle d m Mret Mop) (NonVal (Handle d m Mret Mop'))
    ROp : {m m' : term[ var ]}
        → Reduce m m'
        → ReduceNV (Op m) (NonVal (Op m'))
    
    RId : {p : nonvalue[ var ]}
        → ReduceNV p (NonVal p) 
    RTrans  : (p : nonvalue[ var ])
            → (m n : term[ var ])
            → ReduceNV p m
            → Reduce m n 
            → ReduceNV p n

-- equational reasoning
module Reasoning {var : Set} where

  infix  1 begin_
  infixr 2 _⟶⟨_⟩_ _≡⟨_⟩_
  infix  3 _∎

  begin_ : {p q : term[ var ]} → Reduce p q → Reduce p q
  begin_ reds = reds

  _⟶⟨_⟩_ : (p {q r} : term[ var ]) → Reduce p q → Reduce q r → Reduce p r
  p ⟶⟨ red ⟩ reds = RTrans p _ _ red reds

  _≡⟨_⟩_ : (p {q r} : term[ var ]) → p ≡ q → Reduce q r → Reduce p r
  _≡⟨_⟩_ p {q} {r} refl reds = reds

  _∎ : (p : term[ var ]) → Reduce p p
  p ∎ = RId

-- examples
term1 : {var : Set} → term[ var ]
term1 = NonVal (Add (NonVal (Add (Val (Num 1)) (Val (Num 2)))) (Val (Num 3)))

ex1 : {var : Set} → Reduce {var} 
                      term1
                      (Val (Num 6))
ex1 = 
  begin
    term1
  ≡⟨ refl ⟩
    NonVal (Add (NonVal (Add (Val (Num 1)) (Val (Num 2)))) (Val (Num 3)))
  ⟶⟨ RNonVal RLetAdd1 ⟩
    NonVal
      (Let (NonVal (Add (Val (Num 1)) (Val (Num 2))))
       (λ x → NonVal (Add (Val (Var x)) (Val (Num 3)))))
  ⟶⟨ RNonVal (RLet₁ (RNonVal RDelta+)) ⟩
    NonVal
      (Let (Val (Num 3))
       (λ x → NonVal (Add (Val (Var x)) (Val (Num 3)))))
  ⟶⟨ RNonVal
    (RBetaLet
     (sNonVal (sAdd (sVal (sVar= (Num (1 + 2)))) (sVal sNum)))) ⟩
    NonVal (Add (Val (Num 3)) (Val (Num 3)))
  ⟶⟨ RNonVal RDelta+ ⟩
    Val (Num 6)
  ∎
  where open Reasoning
