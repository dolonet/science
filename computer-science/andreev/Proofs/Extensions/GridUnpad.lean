import ExactGrid
import TableEntries

namespace Andreev.Lines

open Andreev.Network Andreev.Bit DG285.Plane DG285.Grid Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K]
  {s n k : ℕ} {t : Tower F K} {u : Scheme F s} {acc : (Fin n → Bool) → Prop}
  {g : KeptGrid t u k} {c : Circuit n s} {a : ReadableTable K k acc}

/-- The forward image is the unpadded polynomial of the input's circuit layout,
multiplied by the padding product. -/
theorem GridSpec.original (spec : GridSpec g c a) (big : 8*(s-1) < Fintype.card F)
    (b : {v // acc v}) :
    ∃ p : Polys t u c, (forwardPoly a b).val = rootProduct g.Z * p.val ∧
      Represents t u p.val (layout c b.val) := by
  let q := a.equiv.symm b
  have padded : Padded g.U g.Z (lists t u c) (g.Z.card + D F s) q.val.val := by
    rw [g.card]
    exact ⟨q.val.property, fun x => (spec.cell x _).mp (q.property x)⟩
  obtain ⟨p, ⟨old, hp⟩, _⟩ :=
    existsUnique_old_of_padded g.U g.Z g.disjoint (lists t u c) (D F s) padded
  let original : Polys t u c := ⟨p, (g.valid.full c p).mp old⟩
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_two (size_ge_two c)
  obtain ⟨v, represented⟩ := DG285.Plane.backward t u c hs big original
  have bits : read c v = b.val := by
    funext i
    have mem : address t u c i ∈ g.U :=
      g.valid.lines ((mem_selectedLines t u _).mpr ⟨_, _, rfl, Or.inl ⟨c.input i, rfl⟩⟩)
    have nonzero : (rootProduct g.Z).eval (address t u c i) ≠ 0 := fun h =>
      Finset.disjoint_left.mp g.disjoint mem ((eval_rootProduct_eq_zero_iff _ _).mp h)
    have label : q.val.val.eval (address t u c i) ∈ a.symbols i (b.val i) := by
      simpa only [q, Equiv.apply_symm_apply, spec.addr] using a.reads q i
    have eq := (spec.label i (b.val i) _).mp label
    rw [← hp, eval_mul, gridSymbol] at eq
    have decoded := mul_left_cancel₀ nonzero eq
    rw [← read_data t u c represented i]
    change readBit t u (p.eval (address t u c i)) = b.val i
    rw [decoded, symbol, readBit_correct]
  have layout_eq : v.val = layout c b.val := by
    have h : layout c (read c v) = v.val :=
      congrArg Subtype.val ((solutions c).left_inv v)
    rw [bits] at h
    exact h.symm
  exact ⟨original, hp.symm, layout_eq ▸ represented⟩

#print axioms Andreev.Lines.GridSpec.original

end Andreev.Lines
