import LaneSites
import BlockBijective

namespace Andreev.Bit

theorem Lane.cell_place_injective (d : ℕ) :
    Function.Injective (fun a : Lane d => (a.cell, a.place)) := by
  intro a b he
  have hw : blockWord d a.h a.v (a.j / 4) = blockWord d b.h b.v (b.j / 4) :=
    congrArg (fun x : PackSite d × PackIndex d => x.1.1.val) he
  have hr : (d - a.h) % 64 = (d - b.h) % 64 :=
    congrArg (fun x : PackSite d × PackIndex d => x.1.2.val) he
  have hq : (d - a.h) / 64 = (d - b.h) / 64 :=
    congrArg (fun x : PackSite d × PackIndex d => x.2.1.val) he
  have hs : a.j % 4 = b.j % 4 :=
    congrArg (fun x : PackSite d × PackIndex d => x.2.2.val) he
  have hh : a.h = b.h := by
    have := a.level
    have := b.level
    omega
  have ha : a.j / 4 < 2 ^ a.h := by
    have hp := a.pos
    unfold portWidth at hp
    omega
  have hb : b.j / 4 < 2 ^ a.h := by
    rw [hh]
    have hp := b.pos
    unfold portWidth at hp
    omega
  have hv := b.path
  rw [← hh] at hv hw
  obtain ⟨hp, hj⟩ := blockWord_inj a.path hv ha hb hw
  apply Lane.ext
  · exact hh
  · exact hp
  · omega

variable {d : ℕ}

theorem lane_occupied (p : PackSite d) (q : PackIndex d) :
    (∃ a : Lane d, a.cell = p ∧ a.place = q) ↔ q.1.val * 64 + p.2.val ≤ d := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    change (d - a.h) / 64 * 64 + (d - a.h) % 64 ≤ d
    omega
  · intro hn
    let h := d - (q.1.val * 64 + p.2.val)
    have ht : h ≤ d := Nat.sub_le _ _
    have hr : (d - h) % 64 = p.2.val := by
      have := p.2.isLt
      dsimp [h]
      omega
    have hq : (d - h) / 64 = q.1.val := by
      have := p.2.isLt
      dsimp [h]
      omega
    let w := (blockEquiv ht).symm p.1
    have hp : blockWord d h w.1.val w.2.val = p.1.val := by
      rw [← blockEquiv_apply ht w]
      exact congrArg Fin.val ((blockEquiv ht).apply_symm_apply p.1)
    have hj : 4 * w.2.val + q.2.val < portWidth h := by
      have := w.2.isLt
      have := q.2.isLt
      unfold portWidth
      omega
    refine ⟨⟨h, w.1.val, 4 * w.2.val + q.2.val, ht, w.1.isLt, hj⟩, ?_, ?_⟩
    · apply Prod.ext
      · apply Fin.ext
        change blockWord d h w.1.val ((4 * w.2.val + q.2.val) / 4) = p.1.val
        rw [show (4 * w.2.val + q.2.val) / 4 = w.2.val by
          have := q.2.isLt
          omega, hp]
      · exact Fin.ext hr
    · apply Prod.ext
      · exact Fin.ext hq
      · apply Fin.ext
        change (4 * w.2.val + q.2.val) % 4 = q.2.val
        have := q.2.isLt
        omega

end Andreev.Bit

#print axioms Andreev.Bit.Lane.cell_place_injective
#print axioms Andreev.Bit.lane_occupied
