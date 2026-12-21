import SixSystem

namespace Andreev.SixCheck

open Polynomial

theorem block_decomposition (P : ℕ → Prop) :
    (∀ i : Fin 1800, P i.val) ↔
      (∀ (t : Fin 57) (j : Fin 10), P (10*t.val+j.val)) ∧
      (∀ (t : Fin 3) (j : Fin 10), P (570+10*t.val+j.val)) ∧
      (∀ (t : Fin 2) (j : Fin 10), P (600+10*t.val+j.val)) ∧
      (∀ t : Fin 1180, P (620+t.val)) := by
  constructor
  · intro h
    exact ⟨fun t j => h ⟨10*t.val+j.val,by omega⟩,
      fun t j => h ⟨570+10*t.val+j.val,by omega⟩,
      fun t j => h ⟨600+10*t.val+j.val,by omega⟩,fun t => h ⟨620+t.val,by omega⟩⟩
  rintro ⟨h0,h1,h2,h3⟩ i
  by_cases a : i.val < 570
  · rw [show i.val = 10*(i.val/10)+i.val%10 by omega]
    exact h0 ⟨i.val/10,by omega⟩ ⟨i.val%10,by omega⟩
  by_cases b : i.val < 600
  · rw [show i.val = 570+10*((i.val-570)/10)+i.val%10 by omega]
    exact h1 ⟨(i.val-570)/10,by omega⟩ ⟨i.val%10,by omega⟩
  by_cases c : i.val < 620
  · rw [show i.val = 600+10*((i.val-600)/10)+i.val%10 by omega]
    exact h2 ⟨(i.val-600)/10,by omega⟩ ⟨i.val%10,by omega⟩
  · rw [show i.val = 620+(i.val-620) by omega]
    exact h3 ⟨i.val-620,by omega⟩

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] (a b : K)
  (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (card : Fintype.card K = 2^20)
  (U : K[X]) (d : Fin 3 → Fin 1024) (e : Fin 1180 → ZMod 2)

theorem digit_zero (v : K) :
    (∀ j : Fin 10, digitTrace a (highPart v) j.val = 0) ↔ highPart v = 0 := by
  simpa only [digitTrace,wt,Nat.zero_testBit,Bool.false_eq_true,if_false,map_zero,fval_zero]
    using high_bits a b ha hb card v 0 (by decide)

theorem encoded_iff :
    Encodes a b U (fun i => joinBits d e i.val) ↔ Realizes a b U d e := by
  have aux (t : Fin 57) :
      (∀ j : Fin 10, sixFunctional a b U (10*t.val+j.val) =
        liftBit (joinBits d e (10*t.val+j.val))) ↔
        (auxValue a b U t)^1024 = auxValue a b U t := by
    rw [← high_zero_iff, ← digit_zero a b ha hb card]
    apply forall_congr'
    intro j
    rw [functional_aux a b ha hb,joinBits,if_pos (by omega),map_zero]
  have first (t : Fin 3) :
      (∀ j : Fin 10, sixFunctional a b U (570+10*t.val+j.val) =
        liftBit (joinBits d e (570+10*t.val+j.val))) ↔
        firstValue a b U t = fval a (d t).val := by
    unfold firstValue lowPart
    rw [← high_bits a b ha hb card _ _ (d t).isLt]
    apply forall_congr'
    intro j
    rw [functional_first,joinBits,if_neg (by omega),dif_pos (by omega),
      show (570+10*t.val+j.val)%10 = j.val by omega]
    have eq (h : (570+10*t.val+j.val-570)/10 < 3) :
        (⟨(570+10*t.val+j.val-570)/10,h⟩ : Fin 3) = t := Fin.ext (by dsimp;omega)
    rw [eq]
    rfl
  have extra (t : Fin 2) :
      (∀ j : Fin 10, sixFunctional a b U (600+10*t.val+j.val) =
        liftBit (joinBits d e (600+10*t.val+j.val))) ↔ extraValue a b U t = 0 := by
    unfold extraValue
    rw [← digit_zero a b ha hb card]
    apply forall_congr'
    intro j
    rw [functional_extra,joinBits,if_neg (by omega),dif_neg (by omega),if_pos (by omega),map_zero]
    rfl
  have ext (t : Fin 1180) :
      sixFunctional a b U (620+t.val) = liftBit (joinBits d e (620+t.val)) ↔
        externalAt a b U (selected t) = liftBit (e t) := by
    rw [functional_selected,joinBits,if_neg (by omega),dif_neg (by omega),if_neg (by omega),
      dif_pos (by omega)]
    have eq (h : 620+t.val-620 < 1180) : (⟨620+t.val-620,h⟩ : Fin 1180) = t :=
      Fin.ext (by dsimp;omega)
    rw [eq]
  rw [Encodes,block_decomposition (fun i => sixFunctional a b U i = liftBit (joinBits d e i)),
    forall_congr' aux, forall_congr' first, forall_congr' extra, forall_congr' ext]
  unfold Realizes Good
  tauto

theorem realizes_unique : ∃! U, Realizes a b U d e := by
  simp only [← encoded_iff a b ha hb card]
  exact encoded_unique a b ha hb card _

#print axioms block_decomposition
#print axioms digit_zero
#print axioms encoded_iff
#print axioms realizes_unique

end Andreev.SixCheck
