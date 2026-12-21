import SiteRecords
import LaneInjection

namespace Andreev.Bit

variable {d s : ℕ}

noncomputable def packSignals (S R : Lane d → Bool) : Records d :=
  fun p q t => truthBit (∃ a : Lane d,
    a.cell = p ∧ a.place = q ∧ (if t then R a else S a) = true)

theorem packSignals_at (S R : Lane d → Bool) (a : Lane d) (t : Bool) :
    packSignals S R a.cell a.place t = if t then R a else S a := by
  apply Bool.eq_iff_iff.mpr
  rw [packSignals, truthBit_iff]
  constructor
  · rintro ⟨b,hb,hq,ht⟩
    have same : b = a := Lane.cell_place_injective d (Prod.ext hb hq)
    exact same ▸ ht
  · exact fun h => ⟨a,rfl,rfl,h⟩

theorem packSignals_blanks (S R : Lane d → Bool) : Blanks (packSignals S R) := by
  intro p q absent t
  cases h : packSignals S R p q t with
  | false => rfl
  | true =>
    obtain ⟨a,hp,hq,_⟩ := (truthBit_iff _).mp h
    exact (Nat.not_le.mpr absent ((lane_occupied p q).mp ⟨a,hp,hq⟩)).elim

theorem packSignals_read (S R : Lane d → Bool) :
    readSignal (packSignals S R) false = S ∧ readSignal (packSignals S R) true = R := by
  apply readSignal_iff.mp
  intro a
  exact ⟨packSignals_at S R a false, packSignals_at S R a true⟩

theorem Blanks.recover {z : Records d} (hz : Blanks z) :
    packSignals (readSignal z false) (readSignal z true) = z := by
  funext p q t
  by_cases used : q.1.val * 64 + p.2.val ≤ d
  · obtain ⟨a,rfl,rfl⟩ := (lane_occupied p q).mpr used
    rw [packSignals_at]
    cases t <;> rfl
  · rw [packSignals_blanks _ _ p q (Nat.lt_of_not_ge used),hz p q (Nat.lt_of_not_ge used)]

#print axioms packSignals_at
#print axioms packSignals_blanks
#print axioms packSignals_read
#print axioms Blanks.recover

end Andreev.Bit
