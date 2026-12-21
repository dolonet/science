import ReadPanel
import ProductNumber
import SumNumber

namespace Andreev.Bit

variable {s d : ℕ}

theorem signalPanel_child (z : Records d) (x : Fin s → Bool) (a : PackSite d)
    (b : Bool) (q : PackIndex d) (t : Bool) :
    signalPanel z x a (.inl (b,q,t)) = z (a.next b) q t := rfl

theorem signalPanel_input (z : Records d) (x : Fin s → Bool) (a : PackSite d) :
    signalPanel z x a (.inr (.inl 0)) = privateInput x a := rfl

theorem signalPanel_high (z : Records d) (x : Fin s → Bool) (a : PackSite d)
    (c : (Bool × PackIndex d × Bool) ⊕ (Bool × Bool)) :
    signalPanel z x a (.inr (.inr c)) = false := rfl

theorem privateInput_off (x : Fin s → Bool) (a : PackSite d)
    (h : ∀ i : Fin s, rootSite d i.val ≠ a) : privateInput x a = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [privateInput, truthBit_iff] at ht
  obtain ⟨i, hi, _⟩ := ht
  exact h i hi

theorem Numbering.bool_rank_val (b : Bool) : (Numbering.bool.rank b).val = b.toNat := by
  cases b <;> rfl

private theorem rank_pair_val {V W : Type} (e : Numbering V) (f : Numbering W)
    (v : V) (w : W) :
    ((e.prod f).rank (v,w)).val = (f.rank w).val + f.size * (e.rank v).val := rfl

theorem panelNumber_rank_child (d : ℕ) (b : Bool) (q : PackIndex d) (t : Bool) :
    ((panelNumber d).rank (.inl (b,q,t))).val =
      (Numbering.bool.rank b).val * (packSlots d * 8) +
        ((placeNumber d).rank q).val * 2 + (Numbering.bool.rank t).val := by
  simp only [panelNumber, Numbering.rank_inl, rank_pair_val]
  change _ + 2 * _ + (packSlots d * 4 * 2) * _ = _
  ring

theorem panelNumber_rank_input (d : ℕ) :
    ((panelNumber d).rank (.inr (.inl 0))).val = packSlots d * 16 := by
  simp only [panelNumber, Numbering.rank_inr, Numbering.rank_inl]
  change 2 * (packSlots d * 4 * 2) + 0 = _
  ring

theorem panelNumber_rank_high (d : ℕ)
    (c : (Bool × PackIndex d × Bool) ⊕ (Bool × Bool)) :
    packSlots d * 16 + 1 ≤ ((panelNumber d).rank (.inr (.inr c))).val := by
  simp only [panelNumber, Numbering.rank_inr]
  change _ ≤ 2 * (packSlots d * 4 * 2) + (1 + _)
  omega

end Andreev.Bit

#print axioms Andreev.Bit.signalPanel_child
#print axioms Andreev.Bit.signalPanel_input
#print axioms Andreev.Bit.signalPanel_high
#print axioms Andreev.Bit.privateInput_off
#print axioms Andreev.Bit.Numbering.bool_rank_val
#print axioms Andreev.Bit.panelNumber_rank_child
#print axioms Andreev.Bit.panelNumber_rank_input
#print axioms Andreev.Bit.panelNumber_rank_high
