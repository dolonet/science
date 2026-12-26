import Grid.ScanVote

/-! Running the fixed decision programs on raw occurrences. The leaf
callback invokes one local comparison, with a new guess when needed. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def connect (b : Engine) (all p q : Bool) :=
  if b.reverse = all then p || q else p && q

theorem connect_spec (b : Engine) (w p q : Bool) (P Q : Prop)
    (hp : p = true ↔ P) (hq : q = true ↔ Q) :
    connect b w p q = true ↔ branch b w P Q := by
  unfold connect branch
  split <;> simp [hp,hq]

theorem connect_mono (b : Engine) (w p q p' q' : Bool)
    (hp : p = true → p' = true) (hq : q = true → q' = true) :
    connect b w p q = true → connect b w p' q' = true := by
  unfold connect
  split
  · rw [Bool.or_eq_true,Bool.or_eq_true]
    exact Or.imp hp hq
  · rw [Bool.and_eq_true,Bool.and_eq_true]
    exact And.imp hp hq

abbrev Leaf (X : Finset (Point ι)) (l : List (Raw ι B)) := Reg X l → Family → Bool

def Program.read (d : Tape X l) (b : Engine) (u : Leaf X l) (r : Reg X l) : Program → Bool
  | .check t w => (atom d r t == w) != b.reverse
  | .both p q => connect b true (read d b u r p) (read d b u r q)
  | .either p q => connect b false (read d b u r p) (read d b u r q)
  | .cells f p => vote (select b f) (cellsAll d) (fun x => read d b u {r with x := some x} p)
  | .shifts f p => vote (select b f) (offsetsAll d) (fun z => read d b u {r with z := some z} p)
  | .chooseA p => vote (select b .any) (rawAll l) (fun i => read d b u {r with a := some i} p)
  | .chooseB p => vote (select b .any) (rawAll l) (fun i => read d b u {r with b := some i} p)
  | .rows f s p => vote (select b f) (rowsAll d r s) (fun i => read d b u {r with t := i} p)
  | .inner f s p => vote (select b f) (rowsAll d r s) (fun i => read d b u {r with u := i} p)
  | .compare _ f => u r f

theorem read_spec (d : Tape X l) (b : Engine) (u : Leaf X l)
    (hu : ∀ r f, u r f = true ↔ checker r.frame f b) (r : Reg X l) (p : Program) :
    p.read d b u r = true ↔ p.run b r.frame := by
  induction p generalizing r with
  | compare _ f => exact hu _ _
  | check t w =>
    rw [Program.read,Program.run,sense,← atom_scan d r]
    cases w <;> cases b.reverse <;> cases atom d r t <;> decide
  | both _ _ a c | either _ _ a c =>
    rw [Program.read,Program.run]
    exact connect_spec _ _ _ _ _ _ (a r) (c r)
  | cells f p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_cells d) _ _ _ (fun x => ih {r with x := some x})
  | shifts f p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_offsets d) _ _ _ (fun z => ih {r with z := some z})
  | chooseA p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_raw l) _ _ _ (fun i => ih {r with a := some i})
  | chooseB p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_raw l) _ _ _ (fun i => ih {r with b := some i})
  | rows f s p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_rows d r s) _ _ _ (fun i => ih {r with t := i})
  | inner f s p ih =>
    rw [Program.read,Program.run]
    exact vote_iff (enum_rows d r s) _ _ _ (fun i => ih {r with u := i})

theorem read_mono (d : Tape X l) (b : Engine) (u v : Leaf X l)
    (hu : ∀ r f, u r f = true → v r f = true) (r : Reg X l) (p : Program) :
    p.read d b u r = true → p.read d b v r = true := by
  induction p generalizing r with
  | compare _ f => exact hu _ _
  | check _ _ => exact id
  | both _ _ a c | either _ _ a c =>
    rw [Program.read,Program.read]
    exact connect_mono _ _ _ _ _ _ (a r) (c r)
  | cells f p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_cells d) _ _ _ (fun x => ih {r with x := some x})
  | shifts f p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_offsets d) _ _ _ (fun z => ih {r with z := some z})
  | chooseA p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_raw l) _ _ _ (fun i => ih {r with a := some i})
  | chooseB p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_raw l) _ _ _ (fun i => ih {r with b := some i})
  | rows f s p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_rows d r s) _ _ _ (fun i => ih {r with t := i})
  | inner f s p ih =>
    rw [Program.read,Program.read]
    exact vote_mono (positive_rows d r s) _ _ _ (fun i => ih {r with u := i})

end Grid.Scan
