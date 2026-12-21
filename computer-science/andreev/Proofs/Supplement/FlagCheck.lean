import PassCheck

namespace Andreev.ShortTour

open Andreev.VNP Andreev.Direct

theorem guard_ranges {Y I W : Type} {v : Y → W → Bool} {s t : ℕ}
    (valid : Checks id t (Set.range v)) {p : (I → Bool) × Y → Prop}
    (h : Checks (joinRead id v) s p) :
    Checks id (s + t + 1) (fun z : I ⊕ W → Bool =>
      ∃ y, v y = z ∘ Sum.inr ∧ p (z ∘ Sum.inl,y)) := by
  obtain ⟨f,sz,ef⟩ := h
  have raw : Checks id s (fun z => f.eval z = true) := ⟨f,sz,fun _ => Iff.rfl⟩
  have test := valid.pull (v := id) (fun z : I ⊕ W → Bool => z ∘ Sum.inr)
    Sum.inr (fun _ _ => rfl)
  refine (raw.and test).congr ?_
  intro z
  have eq (y : Y) (e : v y = z ∘ Sum.inr) :
      f.eval z = true ↔ p (z ∘ Sum.inl,y) := by
    have read : joinRead id v (z ∘ Sum.inl,y) = z := by
      funext i
      cases i with
      | inl => rfl
      | inr w => exact congrFun e w
    exact read ▸ ef (z ∘ Sum.inl,y)
  constructor
  · rintro ⟨hz,y,e⟩
    exact ⟨y,e,(eq y e).mp hz⟩
  · rintro ⟨y,e,hp⟩
    exact ⟨(eq y e).mpr hp, y,e⟩

variable {M d B : ℕ}

abbrev BitSite (M d B : ℕ) := Edges M ⊕ Flags d B

def validRun (hd : 0 < d) (fit : M < 2^d) (path : Fin M ↪ Position d)
    (root : Fin M) (z : BitSite M d B → Bool) :=
  ∃ w, stamps w = z ∘ Sum.inr ∧ records hd fit path root (z ∘ Sum.inl,w)

theorem check_run (hd : 0 < d) (base : B^4 = 2^d) (fit : M < 2^d)
    (path : Fin M ↪ Position d) (root : Fin M) :
    Checks id (passCost M d B + stampCost (slotCount d) B + 1)
      (validRun (B := B) hd fit path root) := by
  have h := guard_ranges stamps_valid (check_pass hd base fit path root)
  rw [slot_count, Fintype.card_fin] at h
  exact h

#print axioms guard_ranges
#print axioms check_run

end Andreev.ShortTour
