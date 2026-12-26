import Grid.FixedBudgetResult

/-! Executable cross-check for large displayed rows. Accumulate the
reference charge and row in a forward pass, and recover the binary
width without unfolding unary recursion on the table length. -/
namespace Grid.FixedRuntime
open MatchCost Tripartite
variable {α β : Type} {n : ℕ}

def accumulate (f : α → β × ℕ) (xs : List α) (s : List β × ℕ) : List β × ℕ :=
  xs.foldl (fun u x => let r := f x; (r.1::u.1,u.2+r.2+1)) s

theorem accumulated (f : α → β × ℕ) (xs : List α) (s : List β × ℕ) :
    accumulate f xs s = ((mapScan f xs).1.reverse ++ s.1, s.2+(mapScan f xs).2-1) := by
  induction xs generalizing s with
  | nil => simp [accumulate,mapScan]
  | cons a xs ih =>
    rw [show accumulate f (a::xs) s =
      accumulate f xs ((f a).1::s.1,s.2+(f a).2+1) from rfl,ih]
    simp only [mapScan,List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1; omega

def forward (f : α → β × ℕ) (xs : List α) : List β × ℕ :=
  let v := accumulate f xs ([],1)
  (v.1.reverse,v.2)

theorem forward_eq (f : α → β × ℕ) (xs : List α) : forward f xs = mapScan f xs := by
  simp [forward,accumulated]

def reference (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    (List Bool × ℕ) × ℕ :=
  let c := coverMeter L
  if c.1 then
    let h := countMeter part L
    let t := forward (tableRowMeter part L) (List.finRange (2^(outputWidth n+2)))
    ((t.1,budget+h.1),c.2+h.2+t.2+16)
  else (([false,false,false,true],0),c.2+16)

theorem reference_eq (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    reference part L budget = tableMeter part L budget := by
  simp only [reference,forward_eq,tableMeter]

def decode (bits : List Bool) : Option (ℕ × List Bool × ℕ) :=
  (Pipeline.splitOutput bits).map (fun v =>
    (BudgetVerify.binaryWidth v.2.length-1,v.2,Pipeline.little v.1))

theorem decode_eq (bits : List Bool) : decode bits = Pipeline.readOutput bits := by
  simp only [decode,BudgetVerify.binaryWidth_eq,Pipeline.readOutput]

end Grid.FixedRuntime
