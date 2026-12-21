import SixValue
import SixAnswer
import SixBlend
import SixTarget

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K]

def Good (a b : K) (U : K[X]) : Prop :=
  U.degree < 90 ∧ (∀ t, (auxValue a b U t)^1024 = auxValue a b U t) ∧
    ∀ t, extraValue a b U t = 0

def firstData (z x y : Bool) (t : Fin 3) : Fin 1024 :=
  if (if t.val = 0 then z else if t.val = 1 then x else y) then
    if t.val < 2 then 436 else 70
  else 0

def joinBits (d : Fin 3 → Fin 1024) (e : Fin 1180 → ZMod 2) (i : ℕ) : ZMod 2 :=
  if i < 570 then 0
  else if h : i < 600 then wt (d ⟨(i-570)/10,by omega⟩).val (i%10)
  else if i < 620 then 0
  else if h : i < 1800 then e ⟨i-620,by omega⟩ else 0

theorem join_target (z x y : Bool) (u : Fin 64) (i : Fin 1800) :
    joinBits (firstData z x y) (fun j => wt u.val j.val) i.val = targetBits z x y u i.val := by
  rw [target_bits,joinBits]
  split
  · rfl
  next h =>
    split
    next small =>
      simp only [firstData]
      by_cases a : i.val < 580
      · simp [show (i.val-570)/10 = 0 by omega,a, show i.val < 590 by omega]
        cases z <;> simp [wt]
        rfl
      by_cases b : i.val < 590
      · simp [show (i.val-570)/10 = 1 by omega,a,b]
        cases x <;> simp [wt]
        rfl
      · simp [show (i.val-570)/10 = 2 by omega,a,b]
        cases y <;> simp [wt]
        rfl
    next large =>
      simp only [if_neg large,dif_pos i.isLt]

variable [CharP K 2]

def Realizes (a b : K) (U : K[X]) (d : Fin 3 → Fin 1024) (e : Fin 1180 → ZMod 2) : Prop :=
  Good a b U ∧ (∀ t, firstValue a b U t = fval a (d t).val) ∧
    ∀ t, externalAt a b U (selected t) = liftBit (e t)

def Encodes (a b : K) (U : K[X]) (r : Fin 1800 → ZMod 2) : Prop :=
  U.degree < 90 ∧ ∀ i : Fin 1800, sixFunctional a b U i.val = liftBit (r i)

variable [Fintype K] (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
  (card : Fintype.card K = 2^20)

theorem encoded_word (r : Fin 1800 → ZMod 2) (x : Fin (90*20) → ZMod 2) :
    Encodes a b (sixPolynomial a b x) r ↔
      (∀ i : Fin 1800, E (t := 7) sixStart x i.val = r i) := by
  refine ⟨fun h i => ?_,fun h => ⟨sixPolynomial_degree_lt a b x,fun i => ?_⟩⟩
  · apply (liftBit (K := K)).injective
    rw [← functional_read a b ha hb card x i.val (by omega),h.2 i]
  · rw [functional_read a b ha hb card x i.val (by omega), h i]

theorem encoded_unique (r : Fin 1800 → ZMod 2) : ∃! U, Encodes a b U r := by
  obtain ⟨x,hx⟩ := six_certificate.1.surjective r
  refine ⟨sixPolynomial (m := 90) a b x, (encoded_word a b ha hb card r x).2 (congrFun hx), ?_⟩
  intro V hV
  obtain ⟨y,hy⟩ := (sixPolynomial_bijective a b ha hb card 90).surjective ⟨V,hV.1⟩
  have he : sixPolynomial a b y = V := congrArg Subtype.val hy
  rw [← he] at hV ⊢
  have hy2 := (encoded_word a b ha hb card r y).1 hV
  have heq : y = x := by
    apply six_certificate.1.injective
    funext j
    exact (hy2 j).trans (congrFun hx j).symm
  exact congrArg (sixPolynomial (m := 90) a b) heq

#print axioms join_target
#print axioms encoded_word
#print axioms encoded_unique

end Andreev.SixCheck
