import OddBlockAddress

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {θ : F} {s d H T p : ℕ}

private theorem reflected (hH : 0 < H) (θ : F) (u : PackSite d) :
    ∃ a : ℕ, start H + 64*H ≤ a ∧ a < 2*start H ∧
      ∃ b : ℤ, 3*(start H : F) - 1 - location H θ u = (a : F) + θ*b := by
  have ha := coord_range hH u
  unfold start at ha
  have bound : 1 + coord H u ≤ 3 * start H := by unfold start; omega
  refine ⟨3*start H - (1 + coord H u),by unfold start; omega,by unfold start; omega,
    -((u.1.val/H : ℕ) : ℤ),?_⟩
  rw [Nat.cast_sub bound, location]
  simp only [Int.cast_neg,Int.cast_natCast,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem address_coords (hH : 0 < H) (θ : F) (i : Place s d) :
    ∃ a : ℕ, start H ≤ a ∧ a < 2*start H ∧
      ∃ b : ℤ, address H θ i = (a : F) + θ*b := by
  rcases i with j|u
  · obtain ⟨a,ha,hb,e⟩ := reflected hH θ (rootSite d j.val)
    exact ⟨a,le_trans (Nat.le_add_right _ _) ha,hb,e⟩
  · obtain ⟨ha,hb⟩ := coord_range hH u
    refine ⟨coord H u,ha,?_,(u.1.val/H : ℕ),?_⟩
    · unfold start at *
      omega
    · simp only [address, location, Int.cast_natCast]

variable [CharP F p]

theorem reflected_ne (axis : Axis T θ) (hH : 0 < H) (room : 32*start H < p)
    (u v : PackSite d) : 3*(start H : F) - 1 - location H θ u ≠ location H θ v := by
  obtain ⟨a,ha,hb,b,e⟩ := reflected hH θ u
  have hv := coord_range hH v
  intro eq
  have h := (axis.compare a b (coord H v) (v.1.val/H : ℕ)
    (by simpa only [Int.cast_natCast] using e.symm.trans eq)).1
  simp only [Int.cast_natCast] at h
  unfold start at room ha hb hv
  have := below_cast (p := p) (by omega) (by omega) h
  omega

theorem address_injective (axis : Axis T θ) (hH : 0 < H) (size : 2^d = H*T)
    (small : T ≤ H) (room : 32*start H < p) (fit : s ≤ 2^d) :
    Function.Injective (address (s := s) (d := d) H θ) := by
  have inj := location_injective axis hH size small room
  rintro (i|u) (j|v) eq
  · simp only [address, sub_right_inj] at eq
    have same : Fin.castLE fit i = Fin.castLE fit j :=
      rootSite_injective d (inj eq)
    exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin (2^d) => z.val) same))
  · exact (reflected_ne axis hH room (rootSite d i.val) v eq).elim
  · exact (reflected_ne axis hH room (rootSite d j.val) u eq.symm).elim
  · exact congrArg Sum.inr (inj eq)

#print axioms address_coords
#print axioms reflected_ne
#print axioms address_injective

end Andreev.OddPack
