import Grid.PhysicalGenerate

/-! Compiling all the non-comparison tests. The grade of a test is a
function of its fixed syntax alone. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def subGrade (A C : Mask) := visitGrade (probeGrade (arity A) C) A
def sub (F : Book D) (r : Reg X l) (A C : Mask) : Plan X B (subGrade A C) :=
  visit F r A (fun x => probe F r x C)

def memberArg (D : Tape X l) (r : Reg X l) (f : Bool) : Arg X 3 :=
  let x : Arg X 1 := ⟨xval D r,x_length D r⟩
  if f then x.add ⟨zval D r,z_length D r⟩ else x.raise (by decide)

theorem member_value (D : Tape X l) (r : Reg X l) (f : Bool) :
    denote D (memberArg D r f).val =
      (if f then r.frame.decode.x + r.frame.decode.z else r.frame.decode.x) := by
  cases f <;> simp [memberArg,Arg.add,Arg.raise] <;> rfl

def atomGrade : Scan.Test → ℕ
  | .yes => 1
  | .member A _ => probeGrade 3 A
  | .subset A C => subGrade A C
  | .apart A C => visitGrade (probeGrade (arity A) C + 1) A
  | .nonempty A => visitGrade 1 A + 1
  | .narrow _ => rowGrade 1
  | .equal A C => max (subGrade A C) (subGrade C A)+1

def test (F : Book D) (r : Reg X l) : (t : Scan.Test) → Plan X B (atomGrade t)
  | .yes => .bit true
  | .member A f => probe F r (memberArg D r f) A
  | .subset A C => sub F r A C
  | .apart A C => visit F r A (fun x => .flip (probe F r x C))
  | .nonempty A => .flip (visit F r A (fun _ => .bit false))
  | .narrow k => rows F r .proposed (fun u => .bit (rowWidth F u k))
  | .equal A C => .both (sub F r A C) (sub F r C A)

variable {E : Tape (screen n) l}

theorem sub_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (A C : Mask) :
    (sub F r A C).answer E = true ↔ A.eval r.frame.decode ⊆ C.eval r.frame.decode := by
  rw [sub,visit_spec hn F r A _ (fun x => x ∈ C.eval r.frame.decode)
    (fun x => probe_spec hn F r x C)]
  rfl

theorem bit_answer (D : Tape X l) (b : Bool) : (Plan.bit b).answer D = b := rfl

theorem test_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (t : Scan.Test) :
    (test F r t).answer E = true ↔ t.eval r.frame.decode := by
  cases t with
  | yes => simp [test,bit_answer,Scan.Test.eval]
  | member A f => rw [test,probe_spec hn,member_value,Scan.Test.eval]
  | subset A C => exact sub_hit hn F r A C
  | apart A C =>
    rw [test,visit_spec hn F r A _ (fun x => x ∉ C.eval r.frame.decode)
      (fun x => (flip_answer _).trans (not_congr (probe_spec hn F r x C))),
      Scan.Test.eval]
    simp only [disjoint_left]
  | nonempty A =>
    rw [test,flip_answer,visit_spec hn F r A _ (fun _ => False) (fun _ => by simp [bit_answer])]
    simp [Scan.Test.eval,Finset.Nonempty]
  | narrow k =>
    simp only [test,rows_answer hn,Scan.Test.eval,← narrow_all E r k,narrowAll]
    simp only [bit_answer,width_read]
  | equal A C =>
    rw [test,both_answer,sub_hit hn,sub_hit hn,Scan.Test.eval]
    exact ⟨fun h => Subset.antisymm h.1 h.2,fun e => ⟨e.le,e.ge⟩⟩

end Grid.Physical
