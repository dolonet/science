import SixBlocks
import SixPrograms

namespace Andreev.SixCheck

open Polynomial

def suppliedBit (z x y : Bool) (t : Fin 3) : Bool :=
  if t.val = 0 then z else if t.val = 1 then x else y

def responseWord (x y : Bool) (u : Fin 64) : ℕ :=
  (if x then 1 else 0) ^^^ (if y then 2 else 0) ^^^ (Six.phi u).val

variable {K : Type*} [Field K] [CharP K 2]

def SwitchPass (a b : K) (z x y : Bool) (u : Fin 64) (U : K[X]) : Prop :=
  Good a b U ∧
  (∀ t, firstValue a b U t =
    if suppliedBit z x y t then siteProduct a b (kval a b t.val) (sixA.erase t.val) else 0) ∧
  ∀ t, externalAt a b U (selected t) = liftBit (wt u.val t.val)

def Answers (a b : K) (x y : Bool) (u : Fin 64) (U : K[X]) : Prop :=
  (∀ j : Fin 6, digitTrace a (cZero a b U) j.val =
     liftBit (wt (responseWord x y u) j.val)) ∧
  externalAt a b U 1179 = if Six.skip u then 1 else 0

variable [Fintype K] (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
  (card : Fintype.card K = 2^20) (z x y : Bool) (u : Fin 64)

theorem switch_iff (U : K[X]) :
    SwitchPass a b z x y u U ↔
      Realizes a b U (firstData z x y) (fun t => wt u.val t.val) := by
  unfold SwitchPass Realizes
  refine and_congr_right (fun _ => and_congr_left (fun _ => forall_congr' (fun t => ?_)))
  rw [first_product a b ha hb]
  unfold suppliedBit firstData
  by_cases h : (if t.val = 0 then z else if t.val = 1 then x else y) = true
  · simp only [if_pos h]
    split <;> rfl
  · simp only [if_neg h]
    change (firstValue a b U t = 0 ↔ firstValue a b U t = fval a 0)
    rw [fval_zero]

theorem switch_unique : ∃! U, SwitchPass a b z x y u U := by
  simp only [switch_iff a b ha hb]
  exact realizes_unique a b ha hb card _ _

theorem switch_answers (U : K[X]) (pass : SwitchPass a b z x y u U) :
    Answers a b x y u U := by
  have real := (switch_iff a b ha hb z x y u U).1 pass
  have enc := (encoded_iff a b ha hb card U _ _).2 real
  obtain ⟨v,hv⟩ := (sixPolynomial_bijective a b ha hb card 90).surjective ⟨U,enc.1⟩
  have eq : sixPolynomial a b v = U := congrArg Subtype.val hv
  rw [← eq] at enc
  have h := (encoded_word a b ha hb card _ v).1 enc
  have solve (i : Fin 1800) :
      E (t := 7) sixStart v i.val = ∑ j : Fin 9, settings z x y u j * wt (rhsCode j.val) i.val :=
    (h i).trans (join_target z x y u i)
  have read (l : Fin 7) :
      sixFunctional a b U (1800+l.val) =
        liftBit (if l.val < 6 then wt (responseWord x y u) l.val
          else if Six.skip u then 1 else 0) := by
    rw [← eq, functional_read a b ha hb card v _ (by omega),
      six_blend (settings z x y u) v solve, six_answer]
    rfl
  constructor
  · intro j
    rw [← functional_query a b ha hb U j]
    exact (read ⟨j.val,by omega⟩).trans (congrArg liftBit (if_pos j.isLt))
  · have last := read 6
    rw [show (6 : Fin 7).val = 6 from rfl, if_neg (by decide : ¬ 6 < 6)] at last
    rw [← functional_last, last]
    split <;> simp

#print axioms switch_iff
#print axioms switch_unique
#print axioms switch_answers

end Andreev.SixCheck
