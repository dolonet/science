import OddRules
import RunRecords

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network

variable {s d n m : ℕ}

def extend (s : ℕ) (x : Fin n → Bool) (a : Fin s) :=
  if h : a.val < n then x ⟨a.val,h⟩ else false

theorem extend_at (hn : n ≤ s) (x : Fin n → Bool) (j : Fin n) :
    extend s x (Fin.castLE hn j) = x j := by simp [extend,j.isLt]

theorem compiled_inputs (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) :
    let w := writePanel (compileBits d C hm)
    ∃ e : {x // (w.program s).accepts big x} ≃ {x // C.accepted x},
      (∀ x i, (e x).val i = x.val (Fin.castLE hn i)) ∧
      ∀ x, (e.symm x).val = extend s x.val := by
  intro w
  have check (y : Fin s → Bool) : (w.program s).accepts big y ↔
      C.accepted (fun i => y (Fin.castLE hn i)) ∧ ∀ i, n ≤ i.val → y i = false := by
    dsimp only [w]
    rw [writePanel_correct,compileBits_correct C hm hn]
  have ok (x : {x // C.accepted x}) : (w.program s).accepts big (extend s x.val) := by
    refine (check _).mpr ⟨?_,fun i hi => by simp [extend, Nat.not_lt.mpr hi]⟩
    simpa only [extend_at hn] using x.property
  let e : {x // (w.program s).accepts big x} ≃ {x // C.accepted x} :=
    { toFun := fun x => ⟨_,((check _).mp x.property).1⟩
      invFun := fun x => ⟨_,ok x⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        change extend s (fun j => x.val (Fin.castLE hn j)) i = x.val i
        unfold extend
        split
        · rfl
        · next h => exact (((check _).mp x.property).2 i (Nat.le_of_not_gt h)).symm
      right_inv := fun x => Subtype.ext (funext (extend_at hn x.val)) }
  exact ⟨e,fun _ _ => rfl,fun _ => rfl⟩

#print axioms extend_at
#print axioms compiled_inputs

end Andreev.OddPack
