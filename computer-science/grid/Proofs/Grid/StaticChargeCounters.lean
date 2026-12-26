import Grid.StaticChargeFile

/-! Addressed counters live across a call. At every outer and inner
prefix, five simultaneous fields suffice for the two clocks, the two
movement counts and the advertised size of the witness tape. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open Dispatch (steps)

def fields (P : File) (w : List Bool) (i : ℕ)
    (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ) :=
  [i,n,(prefixCost A P w i).reads,(job A u.asSub r l j n).reads,w.length]

theorem fields_le (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ)
    (h : locate A (first P.root) s = some (Focus.start u (.consult r l)))
    (hw : w.length ≤ Wire.certificateLimit A.bits.length P.grade)
    (hi : i ≤ steps A.bits.length P.grade) (hn : n ≤ steps A.bits.length 38) :
    ∀ x ∈ fields A P w i u r l j n, x ≤ reserve A.bits.length P := by
  let k := sizeCode P.root
  have hc : calls r l ≤ width calls P.root := locate_width A calls _ _ _ h
  have hi' : (prefixCost A P w i).reads ≤ computeBound A.bits.length P :=
    (prefix_bound A ht P w i).trans (Nat.mul_le_mul_right _ hi)
  have hn' : (job A u.asSub r l j n).reads ≤ inner A.bits.length k :=
    (job_cost A _ _ _ j ht (hc.trans (Nat.le_add_left _ _)) n).trans (Nat.mul_le_mul_right _ hn)
  intro x hx
  simp only [fields,List.mem_cons,List.mem_nil_iff,or_false] at hx
  unfold reserve
  dsimp only [k] at hn'
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega

theorem fields_pack (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ)
    (h : locate A (first P.root) s = some (Focus.start u (.consult r l)))
    (hw : w.length ≤ Wire.certificateLimit A.bits.length P.grade)
    (hi : i ≤ steps A.bits.length P.grade) (hn : n ≤ steps A.bits.length 38)
    (K e : ℕ) (H : reserve A.bits.length P ≤ K*(A.bits.length+1)^e) :
    let ws := fields A P w i u r l j n
    let W := Live.probeWidth K e A.bits.length
    (Grid.Scan.bitsOf W ws).length = 5*W ∧ Grid.Scan.readWords W (Grid.Scan.bitsOf W ws) 5 = ws := by
  have hf := fields_le A ht P w i s u r l j n h hw hi hn
  let W := Live.probeWidth K e A.bits.length
  have hh : ∀ x ∈ fields A P w i u r l j n, x < 2^W :=
    fun x hx => Live.bound_fits K e _ x ((hf x hx).trans H)
  dsimp only
  refine ⟨?_,Grid.Scan.roundtrip _ _ hh⟩
  unfold Grid.Scan.bitsOf
  rw [Grid.ScanDigits.join_length_uniform _ W,List.length_map]
  · rfl
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact Grid.ScanDigits.encode_length _ _

end Grid.Physical.Static.Charge
