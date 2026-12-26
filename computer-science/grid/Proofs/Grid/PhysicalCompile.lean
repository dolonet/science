import Grid.PhysicalControl

/-! Composition over the program syntax. A comparison can have its own
fixed resource grade. The application to plain scans has no comparison
oracle. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def grade (k : ℕ) : Program → ℕ
  | .check t _ => atomGrade t + 2
  | .both p q | .either p q => max (grade k p + 1) (grade k q + 1) + 2
  | .cells _ p => grade k p+3
  | .shifts _ p | .chooseA p | .chooseB p => grade k p+4
  | .rows _ _ p | .inner _ _ p => rowGrade (grade k p+1)+1
  | .compare _ _ => k

abbrev Tests (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) (k : ℕ) :=
  Reg X l → Family → Plan X B k

def compile (F : Book D) (b : Engine) (u : Tests X l k) (r : Reg X l) :
    (p : Program) → Plan X B (grade k p)
  | .check t w => invert b.reverse (invert (!w) (test F r t))
  | .both p q => binary b true (compile F b u r p) (compile F b u r q)
  | .either p q => binary b false (compile F b u r p) (compile F b u r q)
  | .cells f p => ctrl (select b f) (allCells D)
      (fun x => compile F b u {r with x := some x} p)
  | .shifts f p => ctrl (select b f) (allOffsets D)
      (fun z => compile F b u {r with z := some z} p)
  | .chooseA p => quant (select b .any) (fun x => compile F b u {r with a := some x} p) F
  | .chooseB p => quant (select b .any) (fun x => compile F b u {r with b := some x} p) F
  | .rows f s p => ctrl (select b f) (rows F r s) (fun t => compile F b u {r with t := t} p)
  | .inner f s p => ctrl (select b f) (rows F r s) (fun t => compile F b u {r with u := t} p)
  | .compare _ f => u r f

variable {E : Tape (screen n) l}

theorem cell_ctrl (D : Tape X l) (f : Fold) (p : ↥X → Plan X B i) :
    (ctrl f (allCells D) p).answer D = vote f (cellsAll D) (fun x => (p x).answer D) :=
  ctrl_spec _ _ _ _ (fun _ => rfl)

theorem shift_ctrl (D : Tape X l) (f : Fold) (p : Offset X → Plan X B i) :
    (ctrl f (allOffsets D) p).answer D = vote f (offsetsAll D) (fun x => (p x).answer D) :=
  ctrl_spec _ _ _ _ (fun _ => rfl)

theorem compile_read (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine)
    (u : Tests (screen n) l k) (r : Reg (screen n) l) (p : Program) :
    (compile F b u r p).answer E =
      p.read E b (fun t f => (u t f).answer E) r := by
  induction p generalizing r with
  | compare _ _ => rfl
  | check t w =>
    have h : (test F r t).answer E = atom E r t :=
      Bool.eq_iff_iff.mpr ((test_hit hn F r t).trans (atom_eval E r t).symm)
    rw [compile,invert_answer,invert_answer,h,Program.read]
    cases w <;> cases atom E r t <;> rfl
  | both _ _ a c | either _ _ a c => rw [compile,binary_answer,Program.read,a,c]
  | cells _ _ ih => simp only [compile,cell_ctrl,Program.read,ih]
  | shifts _ _ ih => simp only [compile,shift_ctrl,Program.read,ih]
  | chooseA _ ih | chooseB _ ih => simp only [compile,quant_answer,Program.read,ih]
  | rows _ _ _ ih | inner _ _ _ ih => simp only [compile,row_answer hn,Program.read,ih]

def plain (F : Book D) (p : Program) : Plan X B (grade 1 p) :=
  compile F .plain (fun _ _ => .bit false) (blank X l) p

theorem plain_read (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) :
    (plain F p).answer E = plainScan E p := by
  rw [plain,compile_read hn]
  rfl

end Grid.Physical
