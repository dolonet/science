import Grid.NumericPath

/-! A propagation trigger is a clause satisfying the body test and
failing the test that excludes the proposed head. A forced unit
clause is inspected by the same two tests at its single literal. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
open SignedHorn Implication
open Isolation (Term)

def triggers (P Q : Lit (Point (Fin d)) → Prop) (t : Term (Point (Fin d))) :=
  satisfiesAll P t ∧ ¬satisfiesAll Q t

def rule (F : Book D) (r : Reg X l) (f : Family) (p q : Query X B 20)
    (u : Ref X l) : Plan X B 24 :=
  .both (rowTest F r f p u) (.flip (rowTest F r f q u))

def unit (p q : Query X B 20) (s : Bool) (x : Arg X 3) : Plan X B 22 :=
  let y := x.raise (b:=5) (by decide)
  .both (p s y) (.flip (q s y))

def reason (F : Book D) (r : Reg X l) (f : Family) (p q : Query X B 20) :
    Plan X B 34 :=
  .lift (by decide) (.flip (.both
    (scanField F r.t .pos (fun x => .flip (unit p q false x)))
    (.both (scanField F r.t .neg (fun x => .flip (unit p q true x)))
      (rows F r f.source (fun u => .flip (rule F r f p q u))))))

variable {E : Tape (screen n) l}

theorem reason_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (p q : Query (screen n) B 20)
    (P Q : Lit (Point (Fin d)) → Prop) (hp : Meaning E p P) (hq : Meaning E q Q) :
    (reason F r f p q).answer E = true ↔ ∃ t ∈ constraints r.frame f, triggers P Q t := by
  have hc := (raw_correct E.listing).1
  rw [← some_clause_iff hc,reason,lift_answer,flip_answer,someClause]
  apply not_congr
  rw [both_answer,both_answer,rows_answer hn,eachClause,each_iff hc,each_iff hc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply field_plan F r.t .pos _ (fun x => ¬triggers P Q ⟨∅,{x}⟩)
    intro a
    simp only [flip_answer,unit,both_answer,hp _ _,hq _ _]
    simp [triggers,satisfiesAll,Arg.raise]
  · apply field_plan F r.t .neg _ (fun x => ¬triggers P Q ⟨{x},∅⟩)
    intro a
    simp only [flip_answer,unit,both_answer,hp _ _,hq _ _]
    simp [triggers,satisfiesAll,Arg.raise]
  · apply rows_hit E r _ _ (fun a => ¬triggers P Q (translateRow (f.offset r.frame) (lookup a)))
    intro a
    rw [flip_answer,rule,both_answer,flip_answer,row_test F r f p a P hp,row_test F r f q a Q hq]
    rfl

end Grid.Physical
