import Grid.BudgetVerifyCodec
import Mathlib.Data.List.OfFn

/-! Witnesses are consecutive equal-width records. Each record stores
the black and white cell vectors, then the ordered-pair shift matrix.
There is no untrusted rule-count numeral. A partial record is rejected
and the derived count must not exceed the number of truth-table rows. -/
namespace Grid.BudgetVerify
open Verifier Verifier.Loop

def stride (n : ℕ) := 2*n+n*n

theorem stride_positive {n : ℕ} (h : 0 < n) : 0 < stride n := by
  unfold stride
  exact (Nat.mul_pos (by decide : 0 < 2) h).trans_le (Nat.le_add_right ..)

def slotIndex (n : ℕ) : Slot n ≃ Fin (stride n) :=
  ((Equiv.sumCongr (Equiv.refl (Fin n)) ((Equiv.sumCongr (Equiv.refl (Fin n))
    finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (by
      unfold stride
      omega))

def address (n r : ℕ) : Fin r × Slot n ≃ Fin (r*stride n) :=
  (Equiv.prodCongr (Equiv.refl _) (slotIndex n)).trans finProdFinEquiv

structure Evidence (n N : ℕ) where
  count : ℕ
  bounded : count ≤ N
  bits : List Bool
  length_eq : bits.length = count*stride n

def Evidence.get {n N : ℕ} (e : Evidence n N) (i : Fin e.count) (j : Slot n) : Bool :=
  e.bits.get (Fin.cast e.length_eq.symm (address n e.count (i,j)))

def readEvidence (n N : ℕ) (bits : List Bool) : Option (Evidence n N) :=
  let r := bits.length / stride n
  if h : bits.length = r*stride n ∧ r ≤ N then some ⟨r,h.2,bits,h.1⟩ else none

def printEvidence {n r : ℕ} (w : Fin r → Slot n → Bool) : List Bool :=
  List.ofFn fun i : Fin (r*stride n) =>
    let p := (address n r).symm i
    w p.1 p.2

@[simp] theorem printEvidence_length {n r : ℕ} (w : Fin r → Slot n → Bool) :
    (printEvidence w).length = r*stride n := by simp [printEvidence]

private theorem evidence_ext {n N : ℕ} (a b : Evidence n N)
    (h₁ : a.count = b.count) (h₂ : a.bits = b.bits) : a = b := by
  cases a
  cases b
  simp only at h₁ h₂
  subst_vars
  rfl

theorem evidence_read {n N r : ℕ} (hn : 0 < n) (hr : r ≤ N) (w : Fin r → Slot n → Bool) :
    readEvidence n N (printEvidence w) = some ⟨r,hr,printEvidence w,printEvidence_length w⟩ := by
  have he : (printEvidence w).length / stride n = r := by
    rw [printEvidence_length,Nat.mul_div_left _ (stride_positive hn)]
  unfold readEvidence
  dsimp only
  have hp : (printEvidence w).length = ((printEvidence w).length / stride n)*stride n ∧
      (printEvidence w).length / stride n ≤ N := by rw [he]; exact ⟨printEvidence_length w,hr⟩
  rw [dif_pos hp]
  exact congrArg some (evidence_ext _ _ he rfl)

theorem printed_get {n N r : ℕ} (hr : r ≤ N) (w : Fin r → Slot n → Bool) :
    (⟨r,hr,printEvidence w,printEvidence_length w⟩ : Evidence n N).get = w := by
  funext i j
  unfold Evidence.get printEvidence
  rw [List.get_ofFn]
  change w ((address n r).symm (address n r (i,j))).1
    ((address n r).symm (address n r (i,j))).2 = w i j
  rw [Equiv.symm_apply_apply]

theorem rejected_length {n N : ℕ} (bits : List Bool)
    (h : bits.length ≠ (bits.length / stride n)*stride n) :
    readEvidence n N bits = none := by simp [readEvidence,h]

theorem rejected_count {n N : ℕ} (bits : List Bool) (h : N < bits.length / stride n) :
    readEvidence n N bits = none := by simp [readEvidence,Nat.not_le_of_lt h]

theorem bit_budget_value (b : List Bool) :
    Complexity.Projection.value b.get = Pipeline.little b := by
  induction b with
  | nil => simp [Complexity.Projection.value,Pipeline.little]
  | cons a b ih =>
    rw [Verifier.split_value,Pipeline.little]
    have he : (a::b).get ∘ Fin.succ = b.get := by funext i; rfl
    rw [he,ih]
    cases a <;> simp [Bool.toNat,Nat.add_comm]

namespace Box

theorem full_rows (x : Box) : x.rows.length = 2^volume x.h := by
  rw [x.volume_eq,x.total]

theorem cells_positive (x : Box) : 0 < volume x.h := x.volume_eq.symm ▸ x.width_pos

def rowBit (x : Box) (i : Fin (2^volume x.h)) : Bool :=
  x.rows.get (Fin.cast x.full_rows.symm i)

noncomputable def target (x : Box) : Finset (Finset (Fin x.sides.length → ℤ)) :=
  (Finset.univ.filter (fun E : Verifier.Address (screen x.h) =>
    Verifier.Loop.meaning x.sides_positive x.rowBit E = true)).image Subtype.val

def check (x : Box) (full : Bool) (e : Evidence (volume x.h) (2^volume x.h)) :=
  Verifier.Loop.verifyIndexed x.h full x.budget.get x.rowBit e.get

theorem check_repr (x : Box) (full : Bool) :
    Certificate.Dictionary (screen x.h) full x.target (Pipeline.little x.budget) ↔
      ∃ (e : Evidence (volume x.h) (2^volume x.h)), (x.check full e).1 = true := by
  rw [← bit_budget_value,Box.target,← Verifier.represents_iff]
  apply (Verifier.Loop.indexed_correct x.sides_positive full x.budget.get x.rowBit).trans
  constructor
  · rintro ⟨r,hr,w,hw⟩
    refine ⟨⟨r,hr,printEvidence w,printEvidence_length w⟩,?_⟩
    unfold Box.check
    rwa [printed_get hr w]
  · rintro ⟨e,he⟩
    exact ⟨e.count,e.bounded,e.get,he⟩

end Box

def checker (x : Box) (full : Bool) (bits : List Bool) : Bool :=
  match readEvidence (volume x.h) (2^volume x.h) bits with
  | none => false
  | some e => (x.check full e).1

theorem checker_correct (x : Box) (full : Bool) :
    Certificate.Dictionary (screen x.h) full x.target (Pipeline.little x.budget) ↔
      ∃ bits, bits.length ≤ x.rows.length * stride (volume x.h) ∧ checker x full bits = true := by
  rw [← bit_budget_value,Box.target,← Verifier.represents_iff]
  apply (Verifier.Loop.indexed_correct x.sides_positive full x.budget.get x.rowBit).trans
  constructor
  · rintro ⟨r,hr,w,hw⟩
    refine ⟨printEvidence w,?_ ,?_⟩
    · rw [printEvidence_length,x.full_rows]
      exact Nat.mul_le_mul_right _ hr
    · rw [checker,evidence_read x.cells_positive hr]
      change (x.check full (⟨r,hr,printEvidence w,printEvidence_length w⟩ :
        Evidence (volume x.h) (2^volume x.h))).1 = true
      simpa only [Box.check,printed_get hr w] using hw
  · rintro ⟨bits,_,hb⟩
    unfold checker at hb
    cases he : readEvidence (volume x.h) (2^volume x.h) bits with
    | none => simp [he] at hb
    | some e => exact ⟨e.count,e.bounded,e.get,by simpa only [he] using hb⟩

end Grid.BudgetVerify
