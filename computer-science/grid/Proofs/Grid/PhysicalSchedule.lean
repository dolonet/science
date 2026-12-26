import Grid.PhysicalWalkCost

/-! Composition in the scan cost model. The outer bound pays for
every control node, even when a short-circuit evaluation would skip
its children. Path checks have a second, local scan allowance.
Propagation uses the full Horn round budget. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def oracleWork (F : Book D) (r : Reg X l) (f : Family) :
    (b : Engine) → Witness X b → ℕ
  | .plain, _ => 0
  | .path, cs => (pathMeter F r f cs).2
  | .horn kind, _ =>
    SignedHorn.signedWork kind (domain r.frame f) (constraints r.frame f)
  | .counterexample, _ => X.card

def oracleBound (D : Tape X l) : Engine → ℕ
  | .plain => 0
  | .path => pathBound D
  | .horn _ => SignedHorn.workBound X.card (2*X.card+fan X (prune (input l))) (2*X.card+1)
  | .counterexample => X.card

theorem oracle_bound (F : Book D) (r : Reg X l) (f : Family) (b : Engine) (v : Witness X b) :
    oracleWork F r f b v ≤ oracleBound D b := by
  cases b with
  | plain | counterexample => exact le_rfl
  | path => exact path_bound _ _ _ _
  | horn kind => exact propagation_bound (raw_correct D.listing).1 _ _ _

/-- Per control visit we reserve two suffix scans for literal
multiplicities, a consistency test and one local comparison. -/
def allowance (D : Tape X l) (b : Engine) :=
  1 + 3*B^2 + oracleBound D b

def schedule (D : Tape X l) (p : Plan X B i) (b : Engine) :=
  p.nodes * allowance D b + p.moves D

def budget (D : Tape X l) (i : ℕ) (b : Engine) :=
  (B+4)^i * allowance D b + (B+4)^i * (2*d*i*tapeSize D)

theorem schedule_le (D : Tape X l) (p : Plan X B i) (b : Engine) :
    schedule D p b ≤ budget D i b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (nodes_le p)) (plan_cost D p).2.2

theorem per_visit (F : Book D) (t : Fin l.length) (a : Ref X l) (r : Reg X l) (f : Family)
    (b : Engine) (v : Witness X b) :
    1 + comparisons (F.list (single a .pos) .pos) + comparisons (F.list (single a .neg) .neg) +
      (F.row t .pos).length * (F.row t .neg).length + oracleWork F r f b v ≤ allowance D b := by
  have ha := reference_bounds F a .pos t
  have hb := reference_bounds F a .neg t
  have ho := oracle_bound F r f b v
  unfold allowance
  omega

def Verifies (F : Book D) (b : Engine) (p : Program) (P : Prop) :=
  ((∃ u, (run F p b u).answer D = true) ↔ sense b P) ∧
  (∀ u, (run F p b u).live ≤ grade (cost b) p ∧
    schedule D (run F p b u) b ≤ budget D (grade (cost b) p) b) ∧
  ∀ r f v, oracleWork F r f b v ≤ oracleBound D b

variable {E : Tape (screen n) l}

theorem certify (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine) (p : Program) {P : Prop}
    (h : accepts E p b ↔ sense b P) : Verifies F b p P :=
  ⟨(run_spec hn F p b).trans h,fun _ => ⟨live_le _,schedule_le ..⟩,
    fun _ _ _ => oracle_bound ..⟩

theorem mixed (hn : ∀ i, 1 ≤ n i) (F : Book E)
    {c : Signed.Case} (hw : c.width (prune (input l))) :
    let b := Scan.Case.engine c
    let X := screen n
    let Y := models X (input l)
    (∀ m, Verifies F b (recognize c m) (Y ∈ Recognition.family n m)) ∧
      Verifies F b (invariant c) (White.Closed X Y) ∧
      Verifies F b (dictionary c) (Grid.Dictionary X Y) := by
  obtain ⟨ha,hb,hc⟩ := mixed_list E hw
  exact ⟨fun m => certify hn F _ _ (ha m),certify hn F _ _ hb,certify hn F _ _ hc⟩

end Grid.Physical
