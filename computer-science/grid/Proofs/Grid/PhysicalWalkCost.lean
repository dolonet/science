import Grid.PhysicalWitness

/-! Charges for the indexed path machine. Each choice can trigger at
most one start or edge test. Empty-clause and domain-count scans are
charged before the first choice, including the empty input case. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def effort (D : Tape X l) (p : Plan X B i) := p.nodes * (1 + 3*B^2) + p.moves D

def localBound (D : Tape X l) :=
  (B+4)^32 * (1 + 3*B^2) + (B+4)^32 * (2*d*32*tapeSize D)

theorem local_effort (D : Tape X l) (p : Plan X B i) (h : i ≤ 32) :
    effort D p ≤ localBound D := by
  have hn := (nodes_le p).trans (Nat.pow_le_pow_right (by omega) h)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hn) ((moves_le_nodes D p h).trans (Nat.mul_le_mul_right _ hn))

def stepPlan (F : Book D) (r : Reg X l) (f : Family) :
    WalkRegisters X → IndexedChoice X → Plan X B 32
  | .inl _, some (false,v) => .lift (by decide) (start F r f (cursorAt D v))
  | .inr (_,u,_,_), some (true,v) => edge F r f (cursorAt D u) (cursorAt D v)
  | _, _ => .lift (by decide) (.bit true)

def execute (F : Book D) (r : Reg X l) (f : Family) (s : WalkRegisters X) :
    List (IndexedChoice X) → WalkRegisters X × ℕ
  | [] => (s,0)
  | x :: xs =>
    let next := (machine F r f).feed s x
    let out := execute F r f next xs
    (out.1,1+effort D (stepPlan F r f s x)+out.2)

theorem execute_result (F : Book D) (r : Reg X l) (f : Family) (s : WalkRegisters X)
    (xs : List (IndexedChoice X)) :
    (execute F r f s xs).1 = (machine F r f).run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem execute_steps (F : Book D) (r : Reg X l) (f : Family) (s : WalkRegisters X)
    (xs : List (IndexedChoice X)) :
    (execute F r f s xs).2 ≤ xs.length * (1+localBound D) := by
  induction xs generalizing s with
  | nil => simp [execute]
  | cons x xs ih =>
    rw [execute,List.length_cons,Nat.succ_mul,add_comm (xs.length * _) (1+localBound D)]
    exact Nat.add_le_add (Nat.add_le_add_left (local_effort _ _ le_rfl) 1) (ih _)

def setup (F : Book D) (r : Reg X l) (f : Family) :=
  1+effort D (can F r f emptyQuery) +
    ∑ i : Fin X.card, (1+effort D (start F r f (D.cell i,false)))

def pathMeter (F : Book D) (r : Reg X l) (f : Family) (cs : PathInput X) :=
  let w := machine F r f
  let out := execute F r f w.initial cs.val
  (decide (cs.val.length ≤ 2*w.fuel.val+3) && IndexedWalkChecks.accepted out.1,
    setup F r f + out.2)

theorem meter_answer (F : Book D) (r : Reg X l) (f : Family) (cs : PathInput X) :
    (pathMeter F r f cs).1 = traceOK F r f cs := by
  simp only [pathMeter,execute_result,traceOK]

def pathBound (D : Tape X l) := (5 * B + 4)*(1 + localBound D)

theorem path_bound (F : Book D) (r : Reg X l) (f : Family) (cs : PathInput X) :
    (pathMeter F r f cs).2 ≤ pathBound D := by
  have hh := Finset.sum_le_card_nsmul (univ : Finset (Fin X.card))
    (fun i => 1+effort D (start F r f (D.cell i,false))) (1+localBound D)
    (fun _ _ => Nat.add_le_add_left (local_effort _ _ (by decide)) _)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have he := Nat.add_le_add_left (local_effort D (can F r f emptyQuery) (by decide)) 1
  have hz := Nat.add_le_add (Nat.add_le_add he hh)
    (execute_steps F r f (machine F r f).initial cs.val)
  refine hz.trans ?_
  rw [add_comm (1+localBound D) (X.card * _),← Nat.succ_mul,← add_mul,pathBound]
  exact Nat.mul_le_mul_right _ (by have := D.listing.cells; have := cs.property; omega)

end Grid.Physical
