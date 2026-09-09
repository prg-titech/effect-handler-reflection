module CPS where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)


-- Terms
data Mode : Set where
  current : Mode
  stored  : Mode

data Depth : Set where
  deep    : Depth
  shallow : Depth

interleaved mutual
  data value[_]   (var : Set) : Set
  data frame[_]   (var : Set) : Set
  data cont[_]_   (var : Set) : Mode → Set
  data mcont[_]_  (var : Set) : Mode → Set
  data handler[_] (var : Set) : Set
  data term[_]    (var : Set) : Set

  data value[_] where
    -- x 
    Var : (x : var) → value[ var ]
    -- n 
    Num : (n : ℕ) → value[ var ] 
    -- λx. λj. λm. P
    Fun : (p : var → term[ var ]) → value[ var ] 
  
  data frame[_] where
    -- λx. λj. λm. P
    KFun : (p : var → term[ var ]) → frame[ var ]
  
  data cont[_]_ where
    -- j 
    JVar  : cont[ var ] current
    -- ()
    JNil  : cont[ var ] stored
    -- K :: J 
    JCons : {μ : Mode}
          → (k : frame[ var ]) 
          → (j :  cont[ var ] μ)
          → cont[ var ] μ

  data mcont[_]_ where
    -- m
    MVar  : mcont[ var ] current
    -- ⟨J, d, Kret, H⟩ :: M  
    MCons : {μ : Mode}
          → (j : cont[ var ] μ)
          → (d : Depth)
          → (k : frame[ var ])
          → (h : handler[ var ])
          → (m : mcont[ var ] μ)
          → mcont[ var ] stored
  
  data handler[_] where
    -- λv. λr. λj. λm. P 
    HFun : (h : var → var → term[ var ]) 
         → handler[ var ] 
  
  data term[_] where 
    -- J V M 
    Send : {μ : Mode}
         → (j :  cont[ var ] μ)
         → (v : value[ var ])
         → (m : mcont[ var ] μ)
         → term[ var ]
    -- J (V + W) M
    Add  : {μ : Mode}
         → (j :  cont[ var ] μ)
         → (v : value[ var ])
         → (w : value[ var ])
         → (m : mcont[ var ] μ)
         → term[ var ]
    -- V W J M
    App  : {μ : Mode}
         → (v : value[ var ])
         → (w : value[ var ])
         → (j :  cont[ var ] μ)
         → (m : mcont[ var ] μ)
         → term[ var ]
    -- M @ V J 
    Op   : {μ : Mode}
         → (m : mcont[ var ] μ)
         → (v : value[ var ])
         → (j :  cont[ var ] μ)
         → term[ var ]

-- Substitutions 
-- Assign a value
interleaved mutual
  -- to a term
  data VSubst  {var : Set} : (var →    term[ var ]) → value[ var ] →    term[ var ] → Set  
  -- to a value
  data VSubstV {var : Set} : (var →   value[ var ]) → value[ var ] →   value[ var ] → Set  
  -- to a cont. frame
  data VSubstK {var : Set} : (var →   frame[ var ]) → value[ var ] →   frame[ var ] → Set
  -- to a handler
  data VSubstH {var : Set} : (var → handler[ var ]) → value[ var ] → handler[ var ] → Set    
  -- to a continuation
  data VSubstJ {var : Set} : {μ : Mode} → (var →  cont[ var ] μ) → value[ var ] →  cont[ var ] μ → Set  
  -- to a metacontinuation
  data VSubstM {var : Set} : {μ : Mode} → (var → mcont[ var ] μ) → value[ var ] → mcont[ var ] μ → Set  
  
  data VSubstV where
    -- (x)[v/x] = v
    sVar= : {v : value[ var ]}
          → VSubstV (λ x → Var x) v v
    -- (y)[v/_] = y 
    sVar≠ : {v : value[ var ]} {y : var}
          → VSubstV (λ _ → Var y) v (Var y)
    -- (n)[v/_] = n 
    sNum  : {v : value[ var ]} {n : ℕ}
          → VSubstV (λ _ → Num n) v (Num n)
    -- (λx. λj. λm. P)[v/y] = (λx. λj. λm. P[v/y])
    sFun  : {p  : var → var → term[ var ]}
          → {v  : value[ var ]}
          → {p' : var → term[ var ]}
          → ((x : var) → VSubst (λ y → p y x) v (p' x))
          → VSubstV (λ y → Fun λ x → p y x) v (Fun λ x → p' x)

  data VSubstK where
    -- (λx. λj. λm. P)[v/y] = (λx. λj. λm. P[v/y])
    sKFun : {p  : var → var → term[ var ]}
          → {v  : value[ var ]}
          → {p' : var → term[ var ]}
          → ((x : var) → VSubst (λ y → p y x) v (p' x))
          → VSubstK (λ y → KFun λ x → p y x) v (KFun λ x → p' x)
    
  data VSubstJ where
    -- j[v/_] = j 
    sJVar  : {v : value[ var ]}
           → VSubstJ (λ _ → JVar) v JVar
    -- ()[v/_] = ()
    sJNil  : {v : value[ var ]}
           → VSubstJ (λ _ → JNil) v JNil
    -- (K :: J)[v/x] = (K[v/x]) :: (J[v/x])
    sJCons : {μ : Mode}
           → {v  : value[ var ]}
           → {k  : var → frame[ var ]}
           → {j  : var →  cont[ var ] μ}
           → {k' : frame[ var ]}
           → {j' :  cont[ var ] μ}
           → VSubstK k v k'
           → VSubstJ j v j'
           → VSubstJ (λ x → JCons (k x) (j x)) v (JCons k' j')

  data VSubstM where
    -- m[v/_] = m 
    sMVar  : {v : value[ var ]}
           → VSubstM (λ _ → MVar) v MVar
    -- (<J, d, K, H> :: M)[v/x] = <J[v/x], d, K[v/x], H[v/x]> :: M[v/x]
    sMCons : {μ  : Mode}
           → {v  : value[ var ]}
           → {j  : var → cont[ var ] μ}
           → {d  : Depth}
           → {k  : var → frame[ var ]}
           → {h  : var → handler[ var ]}
           → {m  : var → mcont[ var ] μ}
           → {j' : cont[ var ] μ}
           → {k' : frame[ var ]}
           → {h' : handler[ var ]} 
           → {m' : mcont[ var ] μ}
           → VSubstJ j v j' 
           → VSubstK k v k'
           → VSubstH h v h' 
           → VSubstM m v m' 
           → VSubstM (λ x → MCons (j x) d (k x) (h x) (m x)) v (MCons j' d k' h' m')
  
  data VSubstH where
    -- (λv. λr. λj. λm. P)[w/x] = λv. λr. λj. λm. P[w/x]
    sHFun : {p  : var → var → var → term[ var ]}
          → {w  : value[ var ]}
          → {p' : var → var → term[ var ]}
          → ((v r : var) → VSubst (λ x → p x v r) w (p' v r))
          → VSubstH (λ x → HFun (p x)) w (HFun p')

  data VSubst where
    -- (J V M)[w/x] = J[w/x] V[w/x] M[w/x]
    sSend : {μ  : Mode}
          → {j  : var →  cont[ var ] μ}
          → {v  : var → value[ var ]}
          → {m  : var → mcont[ var ] μ}
          → {w  : value[ var ]}
          → {j' :  cont[ var ] μ}
          → {v' : value[ var ]}
          → {m' : mcont[ var ] μ}
          → VSubstJ j w j'
          → VSubstV v w v' 
          → VSubstM m w m' 
          → VSubst (λ x → Send (j x) (v x) (m x)) w (Send j' v' m')
    -- (J (V₁ + V₂) M)[w/x] = J[w/x] (V₁[w/x] + V₂[w/x]) M[w/x]
    sAdd  : {μ  : Mode}
          → {j   : var →  cont[ var ] μ}
          → {v₁  : var → value[ var ]}
          → {v₂  : var → value[ var ]}
          → {m   : var → mcont[ var ] μ}
          → {w   : value[ var ]}
          → {j'  :  cont[ var ] μ}
          → {v₁' : value[ var ]}
          → {v₂' : value[ var ]}
          → {m'  : mcont[ var ] μ}
          → VSubstJ j w j'
          → VSubstV v₁ w v₁'
          → VSubstV v₂ w v₂' 
          → VSubstM m w m' 
          → VSubst (λ x → Add (j x) (v₁ x) (v₂ x) (m x)) w (Add j' v₁' v₂' m')
    -- (V₁ V₂ J M)[w/x] = V₁[w/x] V₂[w/x] J[w/x] M[w/x]
    sApp  : {μ  : Mode}
          → {v₁  : var → value[ var ]}
          → {v₂  : var → value[ var ]}
          → {j   : var →  cont[ var ] μ}
          → {m   : var → mcont[ var ] μ}
          → {w   : value[ var ]}
          → {v₁' : value[ var ]}
          → {v₂' : value[ var ]}
          → {j'  :  cont[ var ] μ}
          → {m' : mcont[ var ] μ}
          → VSubstV v₁ w v₁'
          → VSubstV v₂ w v₂' 
          → VSubstJ j w j'
          → VSubstM m w m' 
          → VSubst (λ x → App (v₁ x) (v₂ x) (j x) (m x)) w (App v₁' v₂' j' m')
    -- (M @ V J)[w/x] = M[w/x] @ V[w/x] J[w/x] 
    sOp   : {μ  : Mode}
          → {m  : var → mcont[ var ] μ}
          → {v  : var → value[ var ]}
          → {j  : var →  cont[ var ] μ}
          → {w  : value[ var ]}
          → {m' : mcont[ var ] μ}
          → {v' : value[ var ]}
          → {j' :  cont[ var ] μ} 
          → VSubstM m w m'
          → VSubstV v w v'
          → VSubstJ j w j' 
          → VSubst (λ x → Op (m x) (v x) (j x)) w (Op m' v' j')

-- P[W₁/x, W₂/y] = (P[W₁/x])[W₂/y]
data VSubst2 {var : Set} : (var → var → term[ var ]) 
                        → value[ var ] → value[ var ]
                        → term[ var ] → Set where
  sSubst2 : {p   : var → var → term[ var ]}
          → {v w : value[ var ]}
          → {p'  : var → term[ var ]}
          → {p'' : term[ var ]}
          → ((y : var) → VSubst (λ x → p x y) v (p' y))
          → VSubst p' w p''
          → VSubst2 p v w p'' 

-- Substitute a continuation
_◁_ : Mode → Mode → Mode
current ◁ μ = μ
stored  ◁ μ = stored

JSubstJ : {μ ν : Mode} 
        → {var : Set} 
        → cont[ var ] ν → cont[ var ] μ → cont[ var ] (ν ◁ μ)
-- j[j'/j] = j'
JSubstJ JVar j = j
-- ()[j/_] = ()
JSubstJ JNil j = JNil
-- (K :: J)[j'/j] = K :: (J[j'/j])
JSubstJ (JCons k js) j = JCons k (JSubstJ js j)

-- Substitute a continuation & a metacontinuation
JMSubstM : {μ ν : Mode}
         → {var : Set} 
         → mcont[ var ] ν
         → cont[ var ] μ
         → mcont[ var ] μ 
         → mcont[ var ] (ν ◁ μ)
-- m[j'/j, m'/m] = m'
JMSubstM MVar j m = m
-- (<J, d, K, H> :: M)[j'/j, m'/m] = <J[j'/j], d, K, H> :: M[j'/j, m'/m]
JMSubstM (MCons j' d k h m') j m = MCons (JSubstJ j' j) d k h (JMSubstM m' j m)

JMSubst  : {μ : Mode}
         → {var : Set}
         → term[ var ] 
         → cont[ var ] μ 
         → mcont[ var ] μ 
         → term[ var ] 
-- (J V M)[J'/j, M'/m] = J[J'/j] V M[J'/j, M'/m]
JMSubst (Send j v m)  j' m' = Send (JSubstJ j j') v (JMSubstM m j' m')
-- (J (V + W) M)[J'/j, M'/m] = J[J'/j] (V + W) M[J'/j, M'/m]
JMSubst (Add j v w m) j' m' = Add (JSubstJ j j') v w (JMSubstM m j' m')
-- (V W J M)[J'/j, M'/m] = V W J[J'/j] M[J'/j, M'/m]
JMSubst (App v w j m) j' m' = App v w (JSubstJ j j') (JMSubstM m j' m')
-- (M @ V J)[J'/j, M'/m] = M[J'/j, M'/m] @ V J[J'/j]
JMSubst (Op m v j)    j' m' = Op (JMSubstM m j' m') v (JSubstJ j j')


-- Reduction relations

composeK : {var : Set} → frame[ var ] → frame[ var ] → frame[ var ] 
-- (λx. λj. λm. P) ▷ K = λx. λj. λm. P[(K :: j)/j]
composeK (KFun p) k = KFun λ x → JMSubst (p x) (JCons k JVar) MVar

openJ : {var : Set} → cont[ var ] stored → cont[ var ] current
-- () >> j  =  j
openJ JNil = JVar
-- (K :: J) >> j = K :: (J >> j)
openJ (JCons k j) = JCons k (openJ j)

interleaved mutual
  data Reduce  {var : Set} :  term[ var ] →  term[ var ] → Set
  data ReduceV {var : Set} : value[ var ] → value[ var ] → Set
  data ReduceK {var : Set} : frame[ var ] → frame[ var ] → Set
  data ReduceH {var : Set} : handler[ var ] → handler[ var ] → Set  
  data ReduceJ {var : Set} : {μ : Mode} → cont[ var ]  μ →  cont[ var ] μ → Set
  data ReduceM {var : Set} : {μ : Mode} → mcont[ var ] μ → mcont[ var ] μ → Set

  data Reduce where
    -- (λx. λj. λm. P) V J M → P[V/x, J/j, M/m]
    RBetaV : {μ  : Mode}
           → {p  : var → term[ var ]}
           → {v  : value[ var ]}
           → {j  :  cont[ var ] μ}
           → {m  : mcont[ var ] μ}
           → {p' :  term[ var ]}
           → VSubst p v p' 
           → Reduce (App (Fun p) v j m) 
                    (JMSubst p' j m)
    -- ((λx. λj. λm. P) :: J) V M → P[V/x, J/j, M/m]
    RBetaLet : {μ : Mode} 
             → {p  : var → term[ var ]}
             → {v  : value[ var ]}
             → {j  :  cont[ var ] μ}
             → {m  : mcont[ var ] μ}
             → {p' :  term[ var ]}
             → VSubst p v p' 
             → Reduce (Send (JCons (KFun p) j) v m)
                      (JMSubst p' j m)
    -- J (n₁ + n₂) M → J n M 
    RDelta+ : {μ : Mode} 
            → {j : cont[ var ] μ}
            → {n₁ n₂ : ℕ}
            → {m : mcont[ var ] μ}
            → Reduce (Add j (Num n₁) (Num n₂) m)
                     (Send j (Num (n₁ + n₂)) m)
    -- () V (<J, d, (λv. λj. λm. P), H> :: M) → P[V/v, J/j, M/m]
    RHandleRet : {μ : Mode} 
               → {j : cont[ var ] μ}
               → {d : Depth}
               → {v : value[ var ]}
               → {p : var → term[ var ]}
               → {h : handler[ var ]}
               → {m : mcont[ var ] μ}
               → {p' : term[ var ]}
               → VSubst p v p'
               → Reduce (Send JNil v (MCons j d (KFun p) h m))
                        (JMSubst p' j m)
    -- (<J₀, D, K, H> :: M₀) @ V Js → P[V/v, R/r, J₀/j₀, M₀/m₀] 
    -- where
    --   H = λv. λr. λj₀. λm₀. P 
    --   R = λy. λj. λm. Js y (<j, D, K, H> :: m)
    RHandleOpD : {μ : Mode} 
               → {v : value[ var ]}
               → {jc : cont[ var ] stored}
               → {j₀ : cont[ var ] μ}
               → {k  : frame[ var ]}
               → {m₀ : mcont[ var ] μ}
               → {p  : var → var → term[ var ]}
               → {p' : term[ var ]}
               → VSubst2 p v 
                   (Fun λ y → Send jc (Var y) (MCons JVar deep k (HFun p) MVar)) p'
               → Reduce (Op (MCons j₀ deep k (HFun p) m₀) v jc)
                        (JMSubst p' j₀ m₀)
    -- (<J₀, S, K, H> :: M₀) @ V Js → P[V/v, R/r, J₀/j₀, M₀/m₀] 
    -- where
    --   H = λv. λr. λj₀. λm₀. P 
    --   R = λy. λj. λm. (Js >> j) y m
    RHandleOpS : {μ : Mode} 
               → {v : value[ var ]}
               → {jc : cont[ var ] stored}
               → {j₀ : cont[ var ] μ}
               → {k  : frame[ var ]}
               → {m₀ : mcont[ var ] μ}
               → {p  : var → var → term[ var ]}
               → {p' : term[ var ]}
               → VSubst2 p v 
                   (Fun λ y → Send (openJ jc) (Var y) MVar) p'
               → Reduce (Op (MCons j₀ shallow k (HFun p) m₀) v jc)
                        (JMSubst p' j₀ m₀)


    -- congruence rules
    RSendJ : {μ : Mode} 
           → {j j' : cont[ var ] μ}
           → {v : value[ var ]}
           → {m : mcont[ var ] μ}
           → ReduceJ j j' 
           → Reduce (Send j v m) (Send j' v m)
    RSendV : {μ : Mode} 
           → {j : cont[ var ] μ}
           → {v v' : value[ var ]}
           → {m : mcont[ var ] μ}
           → ReduceV v v' 
           → Reduce (Send j v m) (Send j v' m)
    RSendM : {μ : Mode} 
           → {j : cont[ var ] μ}
           → {v : value[ var ]}
           → {m m' : mcont[ var ] μ}
           → ReduceM m m' 
           → Reduce (Send j v m) (Send j v m')
    RAppV  : {μ : Mode} 
           → {v v' w : value[ var ]}
           → {j : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceV v v'
           → Reduce (App v w j m) (App v' w j m) 
    RAppW  : {μ : Mode} 
           → {v w w' : value[ var ]}
           → {j : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceV w w'
           → Reduce (App v w j m) (App v w' j m)
    RAppJ  : {μ : Mode} 
           → {v w : value[ var ]}
           → {j j' : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceJ j j'
           → Reduce (App v w j m) (App v w j' m) 
    RAppM  : {μ : Mode} 
           → {v w : value[ var ]}
           → {j : cont[ var ] μ}
           → {m m' : mcont[ var ] μ}
           → ReduceM m m'
           → Reduce (App v w j m) (App v w j m')
    RAddV  : {μ : Mode} 
           → {v v' w : value[ var ]}
           → {j : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceV v v'
           → Reduce (Add j v w m) (Add j v' w m) 
    RAddW  : {μ : Mode} 
           → {v w w' : value[ var ]}
           → {j : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceV w w'
           → Reduce (Add j v w m) (Add j v w' m)
    RAddJ  : {μ : Mode} 
           → {v w : value[ var ]}
           → {j j' : cont[ var ] μ}
           → {m : mcont[ var ] μ}
           → ReduceJ j j'
           → Reduce (Add j v w m) (Add j' v w m) 
    RAddM  : {μ : Mode} 
           → {v w : value[ var ]}
           → {j : cont[ var ] μ}
           → {m m' : mcont[ var ] μ}
           → ReduceM m m'
           → Reduce (Add j v w m) (Add j v w m')
    ROpJ   : {μ : Mode} 
           → {j j' : cont[ var ] μ}
           → {v : value[ var ]}
           → {m : mcont[ var ] μ}
           → ReduceJ j j' 
           → Reduce (Op m v j) (Op m v j')
    ROpV   : {μ : Mode} 
           → {j : cont[ var ] μ}
           → {v v' : value[ var ]}
           → {m : mcont[ var ] μ}
           → ReduceV v v' 
           → Reduce (Op m v j) (Op m v' j)
    ROpM   : {μ : Mode} 
           → {j : cont[ var ] μ}
           → {v : value[ var ]}
           → {m m' : mcont[ var ] μ}
           → ReduceM m m' 
           → Reduce (Op m v j) (Op m' v j)

    RId : {p : term[ var ]}
        → Reduce p p
    RTrans : (p q r : term[ var ])
        → Reduce p q
        → Reduce q r
        → Reduce p r 

  data ReduceV where
    -- λx. λj. λm. V x j m → V 
    REtaV : {v : value[ var ]}
          → ReduceV (Fun λ x → (App v (Var x) JVar MVar)) v
    
    -- congruence rule 
    RFun : {p p' : var → term[ var ]}
         → ((x : var) → Reduce (p x) (p' x))
         → ReduceV (Fun p) (Fun p')
    
    RId : {v : value[ var ]}
        → ReduceV v v
    RTrans : (u v w : value[ var ])
        → ReduceV u v
        → ReduceV v w
        → ReduceV u w 

  data ReduceK where
    -- congruence rule 
    RKFun : {p p' : var → term[ var ]}
          → ((x : var) → Reduce (p x) (p' x))
          → ReduceK (KFun p) (KFun p') 
    
    RId : {k : frame[ var ]}
        → ReduceK k k
    RTrans : (k₁ k₂ k₃ : frame[ var ])
        → ReduceK k₁ k₂ 
        → ReduceK k₂ k₃
        → ReduceK k₁ k₃ 

  data ReduceJ where
    -- (λx. λj. λm. j x m) :: J → J
    REtaLet : {μ : Mode}
            → {j : cont[ var ] μ}
            → ReduceJ 
                (JCons (KFun λ x → Send JVar (Var x) MVar) j) j
    -- K₁ :: K₂ :: J → (K₁ ▷ K₂) :: J
    RAssoc : {μ : Mode}
           → {k₁ k₂ : frame[ var ]}
           → {j : cont[ var ] μ}
           → ReduceJ (JCons k₁ (JCons k₂ j))
                     (JCons (composeK k₁ k₂) j)
    
    -- congruence rules
    RJConsK : {μ : Mode}
            → {k k' : frame[ var ]}
            → {j : cont[ var ] μ}
            → ReduceK k k' 
            → ReduceJ (JCons k j) (JCons k' j)
    RJConsJ : {μ : Mode}
            → {k : frame[ var ]}
            → {j j' : cont[ var ] μ}
            → ReduceJ j j'
            → ReduceJ (JCons k j) (JCons k j')
    
    RId : {μ : Mode}
        → {j : cont[ var ] μ}
        → ReduceJ j j
    RTrans : {μ : Mode}
           → (j₁ j₂ j₃ : cont[ var ] μ)
           → ReduceJ j₁ j₂
           → ReduceJ j₂ j₃
           → ReduceJ j₁ j₃ 
  
  data ReduceM where
    -- congruence rules
    RMConsJ : {μ : Mode}
            → {j j' : cont[ var ] μ}
            → {d : Depth}
            → {k : frame[ var ]}
            → {h : handler[ var ]}
            → {m : mcont[ var ] μ}
            → ReduceJ j j' 
            → ReduceM (MCons j d k h m) (MCons j' d k h m)
    RMConsK : {μ : Mode}
            → {j : cont[ var ] μ}
            → {d : Depth}
            → {k k' : frame[ var ]}
            → {h : handler[ var ]}
            → {m : mcont[ var ] μ}
            → ReduceK k k' 
            → ReduceM (MCons j d k h m) (MCons j d k' h m)
    RMConsH : {μ : Mode}
            → {j : cont[ var ] μ}
            → {d : Depth}
            → {k : frame[ var ]}
            → {h h' : handler[ var ]}
            → {m : mcont[ var ] μ}
            → ReduceH h h' 
            → ReduceM (MCons j d k h m) (MCons j d k h' m)
    RMConsM : {μ : Mode}
            → {j : cont[ var ] μ}
            → {d : Depth}
            → {k : frame[ var ]}
            → {h : handler[ var ]}
            → {m m' : mcont[ var ] μ}
            → ReduceM m m'
            → ReduceM (MCons j d k h m) (MCons j d k h m')
    
    RId : {μ : Mode}
        → {m : mcont[ var ] μ}
        → ReduceM m m
    RTrans : {μ : Mode}
           → (m₁ m₂ m₃ : mcont[ var ] μ)
           → ReduceM m₁ m₂
           → ReduceM m₂ m₃
           → ReduceM m₁ m₃ 
  
  data ReduceH where
    -- congruence rule
    RHFun : {p p' : var → var → term[ var ]}
          → ((v r : var) → Reduce (p v r) (p' v r))
          → ReduceH (HFun p) (HFun p')

    RId : {h : handler[ var ]}
        → ReduceH h h
    RTrans : (h₁ h₂ h₃ : handler[ var ])
        → ReduceH h₁ h₂
        → ReduceH h₂ h₃
        → ReduceH h₁ h₃ 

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
