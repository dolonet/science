import Grid.LiveCounters
import Grid.CircuitTapeInput

/-! Indexed assignment and image reads use an explicit read-only
cursor. A Horn pass retains the previous vector and writes the next
one in increasing index order. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def peek (bits : List Bool) (j : ℕ) : Bool × ℕ :=
  let c := (Cursor.mk bits 0).skip j
  (c.unread.headD false,2*min c.unread.length 1 + 2*c.position)

theorem peek_val (bits : List Bool) (j : ℕ) :
    (peek bits j).1 = (bits.get? j).getD false := by
  dsimp only [peek]
  rw [(Cursor.skip_spec _ _).1]
  induction j generalizing bits with
  | zero => cases bits <;> rfl
  | succ k ih => cases bits with
    | nil => rfl
    | cons b bits => exact ih bits

theorem peek_moves (bits : List Bool) (j : ℕ) : (peek bits j).2 ≤ 2*bits.length := by
  dsimp only [peek]
  rw [(Cursor.skip_spec _ _).1,(Cursor.skip_spec _ _).2,List.length_drop]
  dsimp only
  omega

def vectorBit (v : Vec X) (j : Fin X.card) := (peek v.val j.val).1

theorem vectorBit_eq (v : Vec X) (j : Fin X.card) : vectorBit v j = atBit (X := X) v j := by
  rw [vectorBit,peek_val,List.get?_eq_get (h := v.property.symm ▸ j.isLt)]
  rfl

def buildVectorBits {α : Type} {m : ℕ} (p : Fin m → α) : List α :=
  (Grid.TimeCircuit.forGates (fun s i => p i :: s) []).reverse

private theorem reverse_fold {α : Type} (ls : List α) (s : List α) :
    (ls.foldl (fun r b => b::r) s).reverse = s.reverse ++ ls := by
  induction ls generalizing s with
  | nil => simp
  | cons a t ih => simp [ih,List.reverse_cons,List.append_assoc]

theorem buildVectorBits_eq {m : ℕ} (p : Fin m → Bool) : buildVectorBits p = List.ofFn p := by
  rw [buildVectorBits,Grid.TimeCircuit.forGates_spec,List.ofFn_eq_map]
  have H := reverse_fold ((List.finRange m).map p) []
  rw [List.foldl_map] at H
  simpa only [List.reverse_nil,List.nil_append] using H

def buildVector (p : Fin X.card → Bool) : Vec X :=
  ⟨buildVectorBits p,by rw [buildVectorBits_eq,List.length_ofFn]⟩

theorem buildVector_eq (p : Fin X.card → Bool) : buildVector p = fill (X := X) p :=
  Subtype.ext (buildVectorBits_eq p)

theorem vector_live_prefix (P : Port F) (old : Vec X) (f : Fin X.card → Bool) (j : ℕ) :
    old.val.length+((buildVector f).val.take j).length ≤ 2*P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  rw [old.property,List.length_take,(buildVector f).property]
  omega

def prefixRead : ℕ → Cursor → List Bool → List Bool × Cursor
  | 0,c,out => (out.reverse,c)
  | _+1,⟨[],pos⟩,out => (out.reverse,⟨[],pos⟩)
  | k+1,⟨b::bs,pos⟩,out => prefixRead k ⟨bs,pos+1⟩ (b::out)

theorem prefixRead_exact (j : ℕ) (c : Cursor) (out : List Bool) :
    prefixRead j c out = (out.reverse ++ c.unread.take j,c.skip j) := by
  induction j generalizing c out with
  | zero => simp [prefixRead,Cursor.skip]
  | succ j ih =>
    obtain ⟨bits,pos⟩ := c
    cases bits with
    | nil => simp [prefixRead,Cursor.skip]
    | cons a bits =>
      rw [prefixRead,ih]
      simp [Cursor.skip,List.reverse_cons,List.append_assoc]

theorem prefixRead_moves (j : ℕ) (c : Cursor) :
    (prefixRead j c []).2.position = c.position + min j c.unread.length := by
  rw [prefixRead_exact,(Cursor.skip_spec j c).2]

end Grid.Physical.Live
