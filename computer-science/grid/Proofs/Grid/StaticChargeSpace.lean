import Grid.StaticChargeStacks

/-! A uniform reservation for the two active controls, address frames,
arithmetic scratch and simultaneous counters. The vector blocks are
added only in the two modes that retain assignments. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open Dispatch (steps)

def standby (M : ℕ) (P : File) :=
  Live.scalarCapacity M P.grade + Fetch.queryBits M (sizeCode P.root)

def scalar (M : ℕ) (P : File) (K e : ℕ) :=
  standby M P + (12*sizeCode P.root+12)*(M+2).size + 5*Live.probeWidth K e M

theorem scalar_log (P : File) (K e : ℕ) :
    ∃ C : ℕ, ∀ M, scalar M P K e ≤ C*(M+2).size := by
  obtain ⟨A,hA⟩ := Live.scalar_logarithmic P.grade
  let k := sizeCode P.root
  let c := 2*k+5*k.size+8
  refine ⟨A+((2*k+24)*3+c)+(12*k+12)+5*(K.size+e+1),fun M => ?_⟩
  let r := (M+2).size
  have hr : 1 ≤ r := Nat.size_pos.mpr (by omega)
  have hc := Nat.le_mul_of_pos_right c hr
  have hw := Nat.le_mul_of_pos_right K.size hr
  have hb : Fetch.queryBits M k ≤ ((2*k+24)*3+c)*r := by
    have hh := Nat.mul_le_mul_left (2*k+24) (bitsPerWord_log M M le_rfl)
    rw [add_mul,mul_assoc]
    change (2*k+24)*_+2*k+5*k.size+8 ≤ _
    dsimp only [c] at hc ⊢
    dsimp only [r] at *
    omega
  have hp : Live.probeWidth K e M ≤ (K.size+e+1)*r := by
    unfold Live.probeWidth
    rw [add_mul (K.size+e) 1,add_mul K.size e,one_mul]
    dsimp only [r] at *
    omega
  rw [add_mul _ (5*(K.size+e+1)),add_mul _ (12*k+12),add_mul A, Nat.mul_assoc 5]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (hA _) hb) _) (Nat.mul_le_mul_left 5 hp)

def simultaneous (P : File) (w : List Bool) (i : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ)
    (y : Stack B) (z : Focus m t) (K e : ℕ) :=
  let loc := (locationFrame B (first P.root) (Focus.start u (.consult r l)) s).length +
    (locationFrame B (second u r l j) z y).length
  let ws := Grid.Scan.bitsOf (Live.probeWidth K e A.bits.length) (fields A P w i u r l j n)
  standby A.bits.length P + (stackUse A P w i u r l j n + loc) + ws.length

theorem simultaneous_bound (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ)
    (h : locate A (first P.root) s = some (Focus.start u (.consult r l)))
    (hw : w.length ≤ Wire.certificateLimit A.bits.length P.grade)
    (hi : i ≤ steps A.bits.length P.grade) (hn : n ≤ steps A.bits.length 38)
    (y : Stack B) (z : Focus m t) (hz : locate A (second u r l j) y = some z)
    (K e : ℕ) (H : reserve A.bits.length P ≤ K*(A.bits.length+1)^e) :
    simultaneous A P w i s u r l j n y z K e ≤ scalar A.bits.length P K e := by
  have hs := stack_reservation A ht P w i s u r l j n h
  have hl := both_locations A ht.1 P.root s u r l j h y z hz
  have hc := (fields_pack A ht P w i s u r l j n h hw hi hn K e H).1
  unfold simultaneous scalar
  dsimp only at hc ⊢
  rw [hc]
  refine Nat.add_le_add_right (Nat.add_le_add_left ((Nat.add_le_add hs hl).trans ?_) _) _
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Grid.Physical.Static.Charge
