import SixCertificate
import SixMatrix
import Mathlib.Algebra.BigOperators.Fin

namespace Andreev.SixCheck

open scoped BigOperators

private def active (z x y : Bool) (u : Fin 64) (j : Fin 9) : Bool :=
  if j.val = 0 then z else if j.val = 1 then x else
    if j.val = 2 then y else u.val.testBit (j.val - 3)

def settings (z x y : Bool) (u : Fin 64) (j : Fin 9) : ZMod 2 :=
  if active z x y u j then 1 else 0

private theorem answer_wt_xor (r s i : Nat) : wt (r.xor s) i = wt r i + wt s i := by
  unfold wt
  change (if (r ^^^ s).testBit i then 1 else 0) = _
  rw [Nat.testBit_xor]
  cases r.testBit i <;> cases s.testBit i <;> decide

private theorem wt_fold (n : Nat) (r : Fin n → Nat) (i : Nat) :
    wt ((List.ofFn r).foldr Nat.xor 0) i = ∑ j : Fin n, wt (r j) i := by
  induction n with
  | zero => simp [wt, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, answer_wt_xor, Fin.sum_univ_succ, ih]

private def responseWord (z x y : Bool) (u : Fin 64) : Nat :=
  (List.ofFn (fun j => if active z x y u j then sixResponse j else 0)).foldr Nat.xor 0

private theorem responseBit :
    ∀ (z x y : Bool) (u : Fin 64) (l : Fin 7),
      (responseWord z x y u).testBit l.val =
        if l.val < 6 then
          ((if x then 1 else 0) ^^^ (if y then 2 else 0) ^^^ (Andreev.Six.phi u).val).testBit l.val
        else Andreev.Six.skip u := by
  decide

/-- The combined response consists of the six gate bits and the skipped check. -/
theorem six_answer (z x y : Bool) (u : Fin 64) (l : Fin 7) :
    (∑ j : Fin 9, settings z x y u j * wt (sixResponse j) l.val) =
      if l.val < 6 then
        wt ((if x then 1 else 0) ^^^ (if y then 2 else 0) ^^^ (Andreev.Six.phi u).val) l.val
      else if Andreev.Six.skip u then 1 else 0 := by
  have h : wt (responseWord z x y u) l.val =
      ∑ j : Fin 9, settings z x y u j * wt (sixResponse j) l.val := by
    unfold responseWord
    rw [wt_fold]
    apply Finset.sum_congr rfl
    intro j _
    cases hj : active z x y u j <;> simp [settings, hj, wt]
  rw [← h]
  unfold wt
  rw [responseBit]
  split <;> simp_all

end Andreev.SixCheck

#print axioms Andreev.SixCheck.six_answer
