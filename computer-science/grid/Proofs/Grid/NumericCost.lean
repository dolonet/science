import Grid.NumericProgram

/-! Charges for the control scans with indexed comparisons. Copying an
assignment is a separate charge. Access to it may cost a full scan for
each address in the comparison. The propagation branch charges those
accesses inside its local evaluator. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}

def overhead (D : Tape X l) (b : Engine) :=
  1 + 3*B^2 + limit D b + (B+1)

def bill (D : Tape X l) (p : Plan X B i) (b : Engine) :=
  p.nodes * overhead D b + p.moves D

def ceilingCost (D : Tape X l) (i : ℕ) (b : Engine) :=
  (B+4)^i * overhead D b + (B+4)^i * (2*d*i*tapeSize D)

theorem covered (D : Tape X l) (p : Plan X B i) (b : Engine) :
    bill D p b ≤ ceilingCost D i b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (nodes_le p)) (plan_cost D p).2.2

theorem charge (hn : ∀ i, 1 ≤ n i) (F : Book E) (t : Fin l.length)
    (a : Ref (screen n) l) (r : Reg (screen n) l) (f : Family) (b : Engine)
    (v : Witness (screen n) b) :
    1 + comparisons (F.list (single a .pos) .pos) + comparisons (F.list (single a .neg) .neg) +
      (F.row t .pos).length * (F.row t .neg).length + work F r f b v + ((screen n).card+1) ≤
        overhead E b := by
  have ha := reference_bounds F a .pos t
  have hb := reference_bounds F a .neg t
  have ho := work_limit hn F r f b v
  have he := E.listing.cells
  unfold overhead
  omega

def Checks (F : Book D) (b : Engine) (p : Program) (P : Prop) :=
  ((∃ u, (program F p b u).answer D = true) ↔ sense b P) ∧
  (∀ u, (program F p b u).live ≤ grade (cost b) p ∧
    bill D (program F p b u) b ≤ ceilingCost D (grade (cost b) p) b) ∧
  ∀ r f v, work F r f b v ≤ limit D b

theorem checks_of (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine)
    (p : Program) {P : Prop} (h : accepts E p b ↔ sense b P) : Checks F b p P :=
  ⟨(program_spec hn F p b).trans h,fun _ => ⟨live_le _,covered ..⟩,
    fun _ _ _ => work_limit hn ..⟩

theorem plain_checks (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) {P : Prop}
    (h : plainScan E p = true ↔ P) : Checks F .plain p P :=
  checks_of hn F .plain p ((fixed_ticket E p .plain () (by intro a; cases a; rfl)).symm.trans h)

end Grid.Physical
