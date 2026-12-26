import Grid.FetchTime
import Grid.FetchFrame

/-! Simultaneous allocations at arbitrary times in the two runs.
The input and witness ports are read-only. Add the previous and
next assignment in Horn mode, or one image in the general case. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

theorem read_header (P : Port F) :
    (BookTape.readLayout P.bits).1 =
      ⟨B,l.length,d,X.card,ScanDigits.width X.card⟩ := by
  rw [P.valid,BookTape.bookTape,BookTape.readLayout_spec,BookTape.bookRows_length]

def occupation (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (r : State X l) (f : Family) (a : Job X) (u : ℕ) (v : WalkRegisters X) :=
  let M := P.bits.length
  let outerCtl := (turns P (act P b) (root D b p) t (.enter [],s) 0).value.1
  let innerCtl := (turns P (operation P .plain) (command D r f a) u (.enter [],[]) 0).value.1
  (pack outerCtl).length + (pack innerCtl).length + t.size + u.size +
    (stateBits r).length + (cursorBits (X:=X) B v).length + span X +
    BookTape.workspaceBits M + queryBits M (rank p+38)

def capacity (M g : ℕ) :=
  (2*(g+40)+15+4+1+20+(2*(g+38)+24))*bitsPerWord M +
    2+8+2*(g+38)+5*(g+38).size+8

theorem allocation (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (r : State X l) (f : Family) (a : Job X) (u : ℕ) (v : WalkRegisters X)
    (ht : t ≤ steps P.bits.length (rank p)) (hu : u ≤ steps P.bits.length 38) :
    occupation P b p s t r f a u v ≤ capacity P.bits.length (rank p) := by
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := D.listing.cells.trans hb
  have ho := (outer_charge P b p s (act P b) (act_eq _ _)).2.2 t
  have hi := (perform_spec P r f a).2.2 u
  have hw : (4*B+7).size ≤ bitsPerWord P.bits.length := Nat.size_le_size (by omega)
  have he : (B+2).size ≤ bitsPerWord P.bits.length := Nat.size_le_size (by omega)
  have hd : digits X ≤ bitsPerWord P.bits.length := Nat.size_le_size (by omega)
  have hf : BookTape.wordBits P.bits.length ≤ bitsPerWord P.bits.length :=
    Nat.size_le_size (by omega)
  have h₁ := (Nat.mul_le_mul (Nat.add_le_add_right ho 1) hw)
  have h₂ := (Nat.mul_le_mul (Nat.add_le_add_right hi 1) hw)
  have h₃ := timeDigits _ _ _ ht
  have h₄ := timeDigits _ _ _ hu
  simp only [occupation,(Dispatch.pack_spec _).1,(state_layout D r).1,(cursor_layout D v).1,span,
    BookTape.workspaceBits,queryBits,capacity]
  linarith only [h₁,h₂,h₃,h₄,he,hd,hf,hw]

def auxiliary (M : ℕ) : Engine → ℕ
  | .plain | .path => 0
  | .horn _ => 2*M
  | .counterexample => M

theorem vector_space (P : Port F) (v w : Vec X) (s : List Bool) (k : SignedHorn.Kind) :
    v.val.length+w.val.length ≤ auxiliary P.bits.length (.horn k) ∧
    (s.take X.card).length ≤ auxiliary P.bits.length .counterexample := by
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := D.listing.cells.trans hb
  simp only [v.property,w.property,List.length_take,auxiliary]
  constructor <;> omega

theorem logarithmic (g : ℕ) :
    ∃ C : ℕ, ∀ M, capacity M g ≤ C*(M+2).size := by
  let A := 2*(g+40)+15+4+1+20+(2*(g+38)+24)
  let c := 2+8+2*(g+38)+5*(g+38).size+8
  refine ⟨A*3+c, fun M => ?_⟩
  have hp : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have hw : bitsPerWord M ≤ 3*(M+2).size := by
    apply Nat.size_le.mpr
    rw [mul_comm 3,pow_mul]
    have hx := Nat.lt_size_self (M+2)
    have hs : 4 ≤ (2^(M+2).size)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ 2^(M+2).size) 2
    rw [pow_succ]
    exact lt_of_lt_of_le (by omega : 4*M+7 < 4*2^(M+2).size) (Nat.mul_le_mul_right _ hs)
  have he : capacity M g = A*bitsPerWord M + c := by dsimp only [capacity,A,c]; ring
  rw [he,add_mul (A*3) c,mul_assoc A 3]
  exact Nat.add_le_add (Nat.mul_le_mul_left A hw) (Nat.le_mul_of_pos_right _ hp)

end Grid.Physical.Fetch
