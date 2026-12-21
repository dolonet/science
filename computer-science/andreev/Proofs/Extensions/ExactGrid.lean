import GridSpec

namespace Andreev.Lines

open Andreev.Network DG285.Plane

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K]
  {s n k : ℕ} {t : Tower F K} {u : Scheme F s}

/-- The readable table has precisely the padded grid cells and labels. -/
theorem KeptGrid.spec (g : KeptGrid t u k) (c : DG285.Grid.Circuit n s)
    (big : 8*(s-1) < Fintype.card F) (acc : (Fin n → Bool) → Prop)
    (eq : ∀ b, DG285.Grid.accepted c b ↔ acc b) :
    ∃ a : ReadableTable K k acc, GridSpec g c a := by
  obtain ⟨r, ha, hm, hr⟩ := g.result c big
  obtain ⟨a, _, hc, haa, hl⟩ := grid_readable c r acc eq
  refine ⟨a, ⟨fun x y => (hc x y).trans (hm x y), haa.trans ha, ?_⟩⟩
  intro i b y
  have hi : address t u c i ∈ g.U :=
    g.valid.lines ((mem_selectedLines t u _).mpr ⟨_, _, rfl, Or.inl ⟨c.input i, rfl⟩⟩)
  have hn : (rootProduct g.Z).eval (address t u c i) ≠ 0 := fun h =>
    Finset.disjoint_left.mp g.disjoint hi ((eval_rootProduct_eq_zero_iff _ _).mp h)
  have marked (v : K) :
      r.rep.marked (r.rep.address i) v ↔ ∃ x, v = gridSymbol g c i x := by
    rw [ha, hm, paddedRow, if_pos hi, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := (data_exact t u c i w).mp hw
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (data_exact t u c i _).mpr ⟨x, rfl⟩, rfl⟩
  have read (x : Bool) : r.rep.read i (gridSymbol g c i x) = x := by
    rw [hr, gridSymbol, mul_div_cancel_left₀ _ hn]
    exact readBit_correct t u x _
  rw [hl]
  constructor
  · rintro ⟨hmarked, hread⟩
    obtain ⟨x, rfl⟩ := (marked _).mp hmarked
    rw [read x] at hread
    rw [hread]
  · rintro rfl
    exact ⟨(marked _).mpr ⟨b, rfl⟩, read b⟩

#print axioms Andreev.Lines.KeptGrid.spec

end Andreev.Lines
