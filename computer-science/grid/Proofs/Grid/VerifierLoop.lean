import Grid.VerifierScreens

/-!
A uniform program over indexed tables. Each cell has explicit signed
coordinates. A row is indexed by its support mask. The loop generator
depends only on five integers and the full/specified shift flag.
-/
namespace Grid.Verifier.Loop
open Gate
variable {d n N r k a : ℕ} {I : Type}

def over (f : Fin n → Gate I a) : Gate I (foldSize n a) :=
  recost (by simp [foldSize]) (chain (· && ·) true f (List.finRange n))

def found (f : Fin n → Gate I a) : Gate I (foldSize n a) :=
  recost (by simp [foldSize]) (chain (· || ·) false f (List.finRange n))

@[simp] theorem eval_over (x : I → Bool) (f : Fin n → Gate I a) :
    eval x (over f) = true ↔ ∀ i, eval x (f i) = true := by
  rw [over,recost_eval,chain_and]
  simp

@[simp] theorem eval_found (x : I → Bool) (f : Fin n → Gate I a) :
    eval x (found f) = true ↔ ∃ i, eval x (f i) = true := by
  rw [found,recost_eval,chain_or]
  simp

abbrev P (n : ℕ) := Fin n × Fin n

def pairs (f : P n → Gate I a) := over fun i => over fun j => f (i,j)
def existsPair (f : P n → Gate I a) := found fun i => found fun j => f (i,j)

@[simp] theorem pairs_spec (x : I → Bool) (f : P n → Gate I a) :
    eval x (pairs f) = true ↔ ∀ p, eval x (f p) = true := by
  simp only [pairs,eval_over,Prod.forall]

@[simp] theorem existsPair_spec (x : I → Bool) (f : P n → Gate I a) :
    eval x (existsPair f) = true ↔ ∃ p, eval x (f p) = true := by
  simp only [existsPair,eval_found,Prod.exists]

abbrev Slot (n : ℕ) := Fin n ⊕ Fin n ⊕ P n

inductive Op (d n N r k : ℕ)
  | equalDiff (axis : Fin d) (p q : P n)
  | pixel (e : Fin N) (i : Fin n)
  | table (e : Fin N)
  | record (a : Fin r) (j : Slot n)
  | budget (a : Fin k)

structure Arrays (d n N r k : ℕ) where
  coord : Fin n → Fin d → ℤ
  address : Fin N → Fin n → Bool
  truth : Fin N → Bool
  rules : Fin r → Slot n → Bool
  budget : Fin k → Bool

def read (z : Arrays d n N r k) : Op d n N r k → Bool
  | .equalDiff i p q => decide (z.coord p.1 i - z.coord p.2 i = z.coord q.1 i - z.coord q.2 i)
  | .pixel e i => z.address e i
  | .table e => z.truth e
  | .record a j => z.rules a j
  | .budget a => z.budget a

section
variable (d n N r k : ℕ)

def diff (p q : P n) :=
  over fun i : Fin d => bit (Op.equalDiff (n:=n) (N:=N) (r:=r) (k:=k) i p q)

def has (a : Fin r) (p : P n) := bit (Op.record (d:=d) (N:=N) (k:=k) a (.inr (.inr p)))

def agree (a : Fin r) := pairs fun p : P n =>
  same (has d n N r k a p) (existsPair fun q => both (has d n N r k a q) (diff d n N r k q p))

def fitsAt (a : Fin r) (p : P n) :=
  over fun i : Fin n =>
    imp (either (bit (.record a (.inl i))) (bit (.record a (.inr (.inl i)))))
      (found fun j => diff d n N r k (j,i) p)

def ok (full : Bool) (a : Fin r) :=
  let mark := fun j => bit (Op.record (d:=d) (n:=n) (N:=N) (k:=k) a j)
  both (agree d n N r k a)
    (both (over fun i : Fin n => nand (mark (.inl i)) (mark (.inr (.inl i))))
    (both (found fun i : Fin n => either (mark (.inl i)) (mark (.inr (.inl i))))
    (both (existsPair (has d n N r k a))
      (pairs fun p => both (imp (has d n N r k a p) (fitsAt d n N r k a p))
        (imp (lit full) (imp (fitsAt d n N r k a p) (has d n N r k a p)))))))

def colour (e : Fin N) (i : Fin n) (p : P n) :=
  found fun j => both (diff d n N r k (j,i) p) (bit (.pixel e j))

def hit (a : Fin r) (e : Fin N) :=
  existsPair fun p : P n =>
    both (has d n N r k a p) (over fun i : Fin n =>
      both (imp (bit (.record a (.inl i))) (colour d n N r k e i p))
        (nand (bit (.record a (.inr (.inl i)))) (colour d n N r k e i p)))

def program (full : Bool) :=
  both (budgetOK k (fun j => (Op.budget j : Op d n N r k)) r)
    (both (over (ok d n N r k full))
     (over fun e : Fin N =>
       same (bit (.table e)) (found fun a : Fin r => hit d n N r k a e)))

end

def run (z : Arrays d n N r k) (full : Bool) :=
  decide (r ≤ N) && eval (read z) (program d n N r k full)

end Grid.Verifier.Loop
