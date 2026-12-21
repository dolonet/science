import SwapNetwork

namespace Andreev.Bit

variable {n m : ℕ}

private noncomputable def chooseSwap (need : Bool → Bool → Prop) : Bool :=
  truthBit (need false true ∨ need true false)

private theorem chooseSwap_spec (need : Bool → Bool → Prop)
    (compatible : ∀ {c u s t}, need c s → need u t → (c = u ↔ s = t))
    {c s : Bool} (has : need c s) : xor c (chooseSwap need) = s := by
  cases c <;> cases s
  · have no : ¬ (need false true ∨ need true false) := by
      rintro (off | off)
      · exact Bool.noConfusion ((compatible has off).mp rfl)
      · exact Bool.noConfusion ((compatible has off).mpr rfl)
    simp [chooseSwap, truthBit, no]
  · have yes : need false true ∨ need true false := Or.inl has
    simp [chooseSwap, truthBit, yes]
  · have yes : need false true ∨ need true false := Or.inr has
    simp [chooseSwap, truthBit, yes]
  · have no : ¬ (need false true ∨ need true false) := by
      rintro (off | off)
      · exact Bool.noConfusion ((compatible has off).mpr rfl)
      · exact Bool.noConfusion ((compatible has off).mp rfl)
    simp [chooseSwap, truthBit, no]

def swapParity (j : Fin n) : Bool := decide (j.val % 2 = 1)

@[simp] theorem swapParity_source (h : n = 2*m) (a : Fin m) (b : Bool) :
    swapParity (swapSource h a b) = b := by
  cases b
  · simp [swapSource, swapParity, halfLeft, halfRight]
  · simp [swapSource, swapParity, halfLeft, halfRight]
    omega

@[simp] theorem halfIndex_swapSource (h : n = 2*m) (a : Fin m) (b : Bool) :
    halfIndex h (swapSource h a b) = a := by
  apply Fin.ext
  cases b
  · simp [swapSource, halfIndex, halfLeft, halfRight]
  · simp [swapSource, halfIndex, halfLeft, halfRight]
    omega

@[simp] theorem swapSource_halfIndex (h : n = 2*m) (j : Fin n) :
    swapSource h (halfIndex h j) (swapParity j) = j := by
  apply Fin.ext
  by_cases ht : j.val % 2 = 1 <;>
    simp [swapSource, halfIndex, swapParity, ht, halfLeft, halfRight] <;> omega

private theorem eq_color_of_source (p : ForwardMatch n)
    {c b : Bool} {i j k : Fin n} (u : p.request c i j) (v : p.request b i k) :
    c = b := by
  have eq := p.outgoing i j k u.1.1 v.1.1
  subst k
  exact u.2.symm.trans v.2

private theorem eq_color_of_return (p : ForwardMatch n)
    {c b : Bool} {i j k : Fin n} (u : p.request c i j) (v : p.request b k j) :
    c = b := by
  have eq := p.incoming i k j u.1.1 v.1.1
  subst k
  exact u.2.symm.trans v.2

private def sendNeed (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) (c b : Bool) : Prop :=
  ∃ j, p.request c (swapSource h a b) j

private def returnNeed (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) (c b : Bool) : Prop :=
  ∃ i, p.request c i (swapSource h a b)

private theorem send_compatible (p : ForwardMatch n) (h : n = 2*m) (a : Fin m)
    {c u s t : Bool} (x : sendNeed p h a c s) (y : sendNeed p h a u t) :
    c = u ↔ s = t := by
  obtain ⟨j, req⟩ := x
  obtain ⟨k, other⟩ := y
  constructor
  · rintro rfl
    have eq := congrArg Prod.fst (p.source_unique c req other
      (congrArg Fin.val ((halfIndex_swapSource h a s).trans (halfIndex_swapSource h a t).symm)))
    simpa only [swapParity_source] using congrArg swapParity eq
  · rintro rfl
    exact eq_color_of_source p req other

private theorem return_compatible (p : ForwardMatch n) (h : n = 2*m) (a : Fin m)
    {c u s t : Bool} (x : returnNeed p h a c s) (y : returnNeed p h a u t) :
    c = u ↔ s = t := by
  obtain ⟨i, req⟩ := x
  obtain ⟨k, other⟩ := y
  constructor
  · rintro rfl
    have eq := congrArg Prod.snd (p.target_unique c req other
      (congrArg Fin.val ((halfIndex_swapSource h a s).trans (halfIndex_swapSource h a t).symm)))
    simpa only [swapParity_source] using congrArg swapParity eq
  · rintro rfl
    exact eq_color_of_return p req other

noncomputable def ForwardMatch.swapLambda (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) : Bool :=
  chooseSwap (sendNeed p h a)

noncomputable def ForwardMatch.swapRho (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) : Bool :=
  chooseSwap (returnNeed p h a)

noncomputable def ForwardMatch.swapTau (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) : Bool :=
  truthBit (p.link (halfLeft h a) (halfRight h a))

theorem ForwardMatch.swapLambda_spec (p : ForwardMatch n) (h : n = 2*m)
    {c : Bool} {i j : Fin n} (req : p.request c i j) :
    xor c (p.swapLambda h (halfIndex h i)) = swapParity i := by
  apply chooseSwap_spec _ (send_compatible p h _)
  exact ⟨j, by simpa only [swapSource_halfIndex] using req⟩

theorem ForwardMatch.swapRho_spec (p : ForwardMatch n) (h : n = 2*m)
    {c : Bool} {i j : Fin n} (req : p.request c i j) :
    xor (swapParity j) (p.swapRho h (halfIndex h j)) = c := by
  have eq : xor c (p.swapRho h (halfIndex h j)) = swapParity j := by
    apply chooseSwap_spec _ (return_compatible p h _)
    exact ⟨i, by simpa only [swapSource_halfIndex] using req⟩
  cases c <;> cases H : p.swapRho h (halfIndex h j) <;> simp_all

theorem ForwardMatch.swapTau_spec (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) :
    p.swapTau h a = true ↔ p.link (halfLeft h a) (halfRight h a) :=
  truthBit_iff _


private theorem sendCode_reads (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) (b side : Bool) :
    p.sendCode b a = swapSendCode side ↔ sendNeed p h a b side := by
  classical
  have required (side : Bool) :
      (∃ i j, p.request b i j ∧ i.val = 2*a.val + side.toNat) ↔
        sendNeed p h a b side := by
    have val : (swapSource h a side).val = 2*a.val + side.toNat := by
      cases side <;> rfl
    constructor
    · rintro ⟨i, j, req, eq⟩
      have index : i = swapSource h a side := Fin.ext (eq.trans val.symm)
      exact ⟨j, index ▸ req⟩
    · rintro ⟨j, req⟩
      exact ⟨_, j, req, val⟩
  have left := required false
  have right := required true
  simp only [Bool.toNat_false, Nat.add_zero] at left
  simp only [Bool.toNat_true] at right
  unfold ForwardMatch.sendCode
  simp only [left, right]
  have incompatible (L : sendNeed p h a b false) (R : sendNeed p h a b true) : False :=
    Bool.noConfusion ((send_compatible p h a L R).mp rfl)
  cases side <;> by_cases L : sendNeed p h a b false <;>
    by_cases R : sendNeed p h a b true <;>
    simp_all [swapSendCode, show (1 : Fin 4) ≠ 2 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) ≠ 2 by decide]

private theorem returnCode_reads (p : ForwardMatch n) (j : Fin n) (b : Bool) :
    p.returnCode j = swapReturnCode b ↔ ∃ i, p.request b i j := by
  classical
  have local_excludes (short : ∃ i, p.link i j ∧ i.val/2 = j.val/2) (c : Bool) :
      ¬ ∃ i, p.request c i j := by
    rintro ⟨k, req⟩
    obtain ⟨i, edge, samePair⟩ := short
    have eq := p.incoming i k j edge req.1.1
    exact req.1.2 (eq ▸ samePair)
  have different (left : ∃ i, p.request false i j) (right : ∃ i, p.request true i j) :
      False := by
    obtain ⟨i, req⟩ := left
    obtain ⟨k, other⟩ := right
    exact Bool.noConfusion (eq_color_of_return p req other)
  cases b <;> unfold ForwardMatch.returnCode swapReturnCode <;> split_ifs <;>
    simp_all [show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide]

/-- Recover the source swap from the two old send selector codes. -/
theorem ForwardMatch.swapLambda_codes (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) :
    p.swapLambda h a = (decide (p.sendCode false a = 2) || decide (p.sendCode true a = 1)) := by
  simp only [ForwardMatch.swapLambda, chooseSwap]
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    show (2 : Fin 4) = swapSendCode true from rfl, sendCode_reads p h a false true,
    show (1 : Fin 4) = swapSendCode false from rfl, sendCode_reads p h a true false]

/-- Recover the return swap from the two old return selector codes. -/
theorem ForwardMatch.swapRho_codes (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) :
    p.swapRho h a =
      (decide (p.returnCode (halfLeft h a) = 3) ||
        decide (p.returnCode (halfRight h a) = 2)) := by
  simp only [ForwardMatch.swapRho, chooseSwap]
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    show (3 : Fin 4) = swapReturnCode true from rfl, returnCode_reads p (halfLeft h a) true,
    show (2 : Fin 4) = swapReturnCode false from rfl, returnCode_reads p (halfRight h a) false]
  change (returnNeed p h a false true ∨ returnNeed p h a true false) ↔
    (returnNeed p h a true false ∨ returnNeed p h a false true)
  exact or_comm

/-- Only code one at the odd return denotes the local wire. -/
theorem ForwardMatch.swapTau_code (p : ForwardMatch n) (h : n = 2*m) (a : Fin m) :
    p.swapTau h a = decide (p.returnCode (halfRight h a) = 1) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [p.swapTau_spec h a, decide_eq_true_eq, ForwardMatch.returnCode]
  have localExists :
      (∃ i, p.link i (halfRight h a) ∧ i.val/2 = (halfRight h a).val/2) ↔
      p.link (halfLeft h a) (halfRight h a) := by
    constructor
    · rintro ⟨i, edge, samePair⟩
      have before : i.val < (halfRight h a).val := p.forward _ _ edge
      change i.val < 2*a.val+1 at before
      change i.val/2 = (2*a.val+1)/2 at samePair
      have left : i = halfLeft h a := Fin.ext (by
        change i.val = 2*a.val
        omega)
      exact left ▸ edge
    · intro edge
      exact ⟨_, edge, by change (2*a.val)/2 = (2*a.val+1)/2; omega⟩
  by_cases wired : p.link (halfLeft h a) (halfRight h a)
  · rw [if_pos (localExists.mpr wired)]
    simp [wired]
  · rw [if_neg (fun yes => wired (localExists.mp yes))]
    split_ifs <;> simp_all [show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) ≠ 1 by decide]

#print axioms ForwardMatch.swapLambda_codes
#print axioms ForwardMatch.swapRho_codes
#print axioms ForwardMatch.swapTau_code

#print axioms ForwardMatch.swapLambda_spec
#print axioms ForwardMatch.swapRho_spec
#print axioms ForwardMatch.swapTau_spec

end Andreev.Bit
