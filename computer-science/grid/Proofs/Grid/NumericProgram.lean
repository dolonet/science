import Grid.HornMeter

/-! Indexed versions of every comparison. The propagation branch builds
all its tests from the same raw listing as the other three modes. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def trace (F : Book D) (r : Reg X l) (f : Family) (cs : PathInput X) :=
  let w := indexMachine F r f
  decide (cs.val.length ≤ 2*w.fuel.val+3) &&
    IndexedWalkChecks.accepted (w.run w.initial cs.val)

def localCheck (F : Book D) (r : Reg X l) (f : Family) :
    (b : Engine) → Witness X b → Plan X B (cost b)
  | .plain, _ => .bit false
  | .path, cs => .bit (trace F r f cs)
  | .horn kind, _ => .bit (!(hornRun F r f kind).1)
  | .counterexample, v => ticket F r f (atBit (X:=X) (fill (X:=X) v))

def applied (F : Book D) (b : Engine) (u : Choices X l b) :=
  fun r f => localCheck F r f b (u r f)

def program (F : Book D) (p : Program) (b : Engine) (u : Choices X l b) :=
  compile F b (applied F b u) (blank X l) p

variable {E : Tape (screen n) l}

theorem local_eq (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (b : Engine) (v : Witness (screen n) b) :
    localCheck F r f b v = leaf F r f b v := by
  cases b with
  | plain => rfl
  | path => simp only [localCheck,leaf,trace,traceOK,index_machine]
  | horn kind => simp only [localCheck,leaf,(horn_spec hn F r f kind).1]
  | counterexample =>
    have hv : atBit (X:=screen n) (fill (X:=screen n) v) = v := funext (read_fill v)
    simp only [localCheck,leaf,hv]

theorem program_eq (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) (b : Engine)
    (u : Choices (screen n) l b) : program F p b u = run F p b u := by
  have he : applied F b u = used F b u := by
    funext r f
    exact local_eq hn F r f _ _
  rw [program,he,run]

theorem program_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) (b : Engine) :
    (∃ u, (program F p b u).answer E = true) ↔ accepts E p b := by
  simp only [program_eq hn,run_spec hn]

def work (F : Book D) (r : Reg X l) (f : Family) :
    (b : Engine) → Witness X b → ℕ
  | .plain, _ => 0
  | .path, cs => (pathMeter F r f cs).2 + cs.val.length
  | .horn kind, _ => (hornRun F r f kind).2
  | .counterexample, _ => X.card

def limit (D : Tape X l) : Engine → ℕ
  | .plain => 0
  | .path => pathBound D + (4*B+3)
  | .horn _ => hornBound D
  | .counterexample => B

theorem work_limit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (b : Engine) (v : Witness (screen n) b) :
    work F r f b v ≤ limit E b := by
  cases b with
  | plain => exact le_rfl
  | path =>
    exact Nat.add_le_add (path_bound F r f v) (v.property.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ E.listing.cells) _))
  | counterexample => exact E.listing.cells
  | horn kind => exact (horn_spec hn F r f kind).2

end Grid.Physical
