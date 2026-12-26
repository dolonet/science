import Grid.FetchStep

/-! The meter is an observation of the run. Removing its accumulator
leaves the very same state transitions. -/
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

def turns (P : Port F) (f : Action (Op X l)) (q : Node X l) :
    ℕ → Machine B → ℕ → Meter (Machine B)
  | 0,v,u => ⟨v,u⟩
  | t+1,v,u =>
    let z := advance P f q v
    turns P f q t z.value (u+z.reads)

theorem turns_spec (P : Port F) (f : Action (Op X l)) (q : Node X l)
    (t : ℕ) (v : Machine B) (u : ℕ) (h : ∀ j, depth (drive f (code P q) j v).1 ≤ k) :
    (turns P f q t v u).value = drive f (code P q) t v ∧
    (turns P f q t v u).reads ≤ u+t*((k+1)*accesses B) := by
  induction t generalizing v u with
  | zero => simp [turns,drive]
  | succ t ih =>
    have hv : depth v.1 ≤ k := h 0
    have hc : (advance P f q v).reads ≤ (k+1)*accesses B := (advance_spec P f q v).2.trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hv))
    simp only [turns,(advance_spec P _ _ _).1,drive]
    obtain ⟨he,hc'⟩ := ih (Dispatch.step f (code P q) v)
      (u+(advance P f q v).reads) (fun j => h (j+1))
    rw [Nat.succ_mul]
    exact ⟨he,hc'.trans (by omega)⟩

def issue (P : Port F) (f : Action (Op X l)) (q : Node X l)
    (s : List Bool) (g : ℕ) := turns P f q (steps P.bits.length g) (.enter [],s) 0

def reloadCap (M g : ℕ) := steps M g * ((g+1)*accesses M)

theorem issue_spec (P : Port F) (f : Action (Op X l)) (q : Node X l)
    (s : List Bool) (hg : (code P q).height ≤ k) :
    (issue P f q s k).value =
      (.ret [] ((code P q).eval f s).1,((code P q).eval f s).2) ∧
    (issue P f q s k).reads ≤ reloadCap P.bits.length k ∧
    ∀ t, depth (turns P f q t (.enter [],s) 0).value.1 ≤ k := by
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := (weight_bound _ hg).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hb 4) k)
  obtain ⟨he,hd⟩ := Dispatch.machine f _ _ _ hg hc s
  have hh t := turns_spec P f q t _ 0 hd
  refine ⟨(hh _).1.trans he,?_,fun t => by rw [(hh t).1]; exact hd t⟩
  have hm : accesses B ≤ accesses P.bits.length := Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.succ_le_succ hb)) _
  apply (hh (steps P.bits.length k)).2.trans
  rw [zero_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)

end Grid.Physical.Fetch
