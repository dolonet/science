import Grid.PhysicalPlain

/-! Inspect every literal of every induced clause by address. This
covers forced singleton clauses and the displaced rows. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

open Implication
def deltaArg (D : Tape X l) (r : Reg X l) : Family → Arg X 2
  | .translated => direction D r false
  | _ => ⟨[],by simp⟩

theorem delta_value (D : Tape X l) (r : Reg X l) (f : Family) :
    denote D (deltaArg D r f).val = f.offset r.frame := by
  cases f <;> simp [deltaArg,Family.offset]

abbrev Query (X : Finset (Point (Fin d))) (B i : ℕ) := Bool → Arg X 5 → Plan X B i

def rowTest (F : Book D) (r : Reg X l) (f : Family) (p : Query X B i)
    (u : Ref X l) : Plan X B (max (i+1) (i+1)+1) :=
  .both (scanField F u .pos (fun x => p true (x.add (deltaArg D r f))))
    (scanField F u .neg (fun x => p false (x.add (deltaArg D r f))))

def satisfiesAll (P : Lit (Point (Fin d)) → Prop) (t : Isolation.Term (Point (Fin d))) :=
  (∀ x ∈ t.pos, P (x,true)) ∧ ∀ x ∈ t.neg, P (x,false)

def Meaning (D : Tape X l) (p : Query X B i) (P : Lit (Point (Fin d)) → Prop) :=
  ∀ s a, (p s a).answer D = true ↔ P (denote D a.val,s)

theorem row_test (F : Book D) (r : Reg X l) (f : Family) (p : Query X B i)
    (u : Ref X l) (P : Lit (Point (Fin d)) → Prop) (h : Meaning D p P) :
    (rowTest F r f p u).answer D = true ↔
      satisfiesAll P (translateRow (f.offset r.frame) (lookup (unpack u))) := by
  rw [rowTest,both_answer,satisfiesAll]
  simp only [translateRow,shift,image_forall]
  refine and_congr ?_ ?_
  · apply field_plan F u .pos _ (fun x => P (x+f.offset r.frame,true))
    intro a
    rw [h]; simp [Arg.add,delta_value]
  · apply field_plan F u .neg _ (fun x => P (x+f.offset r.frame,false))
    intro a
    rw [h]; simp [Arg.add,delta_value]

def clauseGrade (i : ℕ) :=
  max (i+2) (max (i+2) (rowGrade (max (i+1) (i+1)+2))+1)+1

def noClause (F : Book D) (r : Reg X l) (f : Family) (p : Query X B i) :
    Plan X B (clauseGrade i) :=
  .both (scanField F r.t .pos (fun x => .flip (p false (x.raise (by decide)))))
    (.both (scanField F r.t .neg (fun x => .flip (p true (x.raise (by decide)))))
      (rows F r f.source (fun u => .flip (rowTest F r f p u))))

variable {E : Tape (screen n) l}

theorem no_clause (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (p : Query (screen n) B i) (P : Lit (Point (Fin d)) → Prop) (h : Meaning E p P) :
    (noClause F r f p).answer E = true ↔
      eachClause r.frame f (fun t => ¬satisfiesAll P t) := by
  have hc := (raw_correct E.listing).1
  rw [noClause,both_answer,both_answer,rows_answer hn,eachClause,each_iff hc,each_iff hc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply field_plan F r.t .pos _ (fun x => ¬satisfiesAll P ⟨∅,{x}⟩)
    intro a
    rw [flip_answer,h]
    simp [satisfiesAll,Arg.raise]
  · apply field_plan F r.t .neg _ (fun x => ¬satisfiesAll P ⟨{x},∅⟩)
    intro a
    rw [flip_answer,h]
    simp [satisfiesAll,Arg.raise]
  · exact rows_hit E r _ _ (fun a => ¬satisfiesAll P (translateRow (f.offset r.frame) (lookup a)))
      (fun a => (flip_answer _).trans (not_congr (row_test F r f p a P h)))

end Grid.Physical
