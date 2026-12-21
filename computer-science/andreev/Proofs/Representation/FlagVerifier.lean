import OffsetSpec

namespace Andreev.Bit

open Polynomial

private theorem flagged_iff {p : Polynomial ℕ} {R : BitRelation} {x w : List Bool} :
    flagged p R x w ↔
      w = List.replicate (p.eval x.length + 1) false ∨
        (w.get? 0 = some true ∧ R x w.tail) := by
  cases w with
  | nil => simp [flagged]
  | cons b w => cases b <;> simp [flagged]

theorem flagged_fixed {p : Polynomial ℕ} {R : BitRelation} (h : FixedVerifier p R) :
    FixedVerifier (p + 1) (flagged p R) := by
  constructor
  · let T := List Bool × List Bool
    let a (t : T) := t.1
    let b (t : T) := t.2
    have left := WordTime.fst a b
    have right := WordTime.snd a b
    have count := (left.trans (WordTime.length a)).poly (p + 1)
    have zeros : WordTime (fun t => wordPair (a t) (b t))
        (fun t => List.replicate (p.eval (a t).length + 1) false) := by
      simpa only [marks, List.map_replicate, eval_add, eval_one] using
        count.trans (WordTime.map _ (fun _ => false))
    have zeroTest := right.listEq zeros
    have head := right.trans (WordTime.firstOption b)
    have tail := right.trans (WordTime.tail b)
    have original := h.1.run left tail
    have trueTest := head.two original (fun o accepted => decide (o = some true) && accepted)
    refine (zeroTest.two trueTest (· || ·)).congr (fun _ => rfl) ?_
    intro t
    apply congrArg (fun v => [v])
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, Bool.and_eq_true, truthBit_iff, decide_eq_true_eq,
      decide_eq_true_eq, truthBit_iff, flagged_iff]
  · intro x w hw
    rw [eval_add, eval_one]
    rcases hw with rfl | ⟨v, rfl, hv⟩
    · exact List.length_replicate ..
    · rw [List.length_cons, h.2 x v hv, Nat.succ_eq_add_one]

#print axioms flagged_fixed

end Andreev.Bit
