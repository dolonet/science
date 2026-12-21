import PrivatePanel
import PadPolynomials
import LocalLists

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K]
  [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {T : Finset K} {m : ℕ}
  (S : RowSystem F K X Y D R T) (e : BitFrame F m) (hm : 0 < m) (a : X) (Z : Finset K)

/-- Read the first bit after undoing the padding at a site. -/
noncomputable def lowReading : K →ₗ[Bit] Bit :=
  let unpad := LinearMap.mul F K ((Andreev.rootProduct Z).eval (S.siteAddress a))⁻¹
  let first := (LinearMap.fst F F F).comp ((S.readings a).toLinearMap.comp unpad)
  (e.lowBit hm).comp (first.restrictScalars Bit)

theorem lowReading_apply (v : K) :
    lowReading S e hm a Z v =
      e.lowBit hm (S.readings a (v / (Andreev.rootProduct Z).eval (S.siteAddress a))).1 := by
  let q := (Andreev.rootProduct Z).eval (S.siteAddress a)
  change e.lowBit hm (S.readings a (q⁻¹ * v)).1 = e.lowBit hm (S.readings a (v / q)).1
  rw [div_eq_mul_inv, mul_comm v]

private theorem site_padding_ne_zero (hd : Disjoint T Z) :
    (Andreev.rootProduct Z).eval (S.siteAddress a) ≠ 0 :=
  fun hz => Finset.disjoint_left.mp hd (S.address (.inl a)).property
    ((Andreev.eval_rootProduct_eq_zero_iff Z (S.siteAddress a)).mp hz)

theorem lowReading_onto (hd : Disjoint T Z) :
    Function.Surjective (lowReading S e hm a Z) := by
  suffices lift : ∀ b : Bool, ∃ v, lowReading S e hm a Z v = scalarBit b by
    intro b
    fin_cases b
    · exact lift false
    · exact lift true
  intro b
  refine ⟨(Andreev.rootProduct Z).eval (S.siteAddress a) *
    (S.readings a).symm (if b then 1 else 0, 0), ?_⟩
  rw [lowReading_apply, mul_div_cancel_left₀ _ (site_padding_ne_zero S a Z hd),
    LinearEquiv.apply_symm_apply, e.low_scalar hm b]

theorem lowReading_row [DecidableEq K] (hd : Disjoint T Z) (P : X → F → F → Prop)
    (b : Bit) (h : ∀ v w, P a v w ↔ e.lowBit hm v = b) (y : K) :
    y ∈ Andreev.paddedRow T Z (localLists S id P) (S.siteAddress a) ↔
      lowReading S e hm a Z y = b := by
  have ha : S.siteAddress a ∈ T := (S.address (.inl a)).property
  have hn := site_padding_ne_zero S a Z hd
  have hmem := (mem_local_site S id P a (y / (Andreev.rootProduct Z).eval (S.siteAddress a))).trans
    (h _ _)
  simp only [id_eq] at hmem
  rw [Andreev.paddedRow, if_pos ha, lowReading_apply, ← hmem]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [mul_div_cancel_left₀ _ hn]
  · intro hy
    exact ⟨_, hy, mul_div_cancel₀ _ hn⟩

#print axioms Andreev.Bit.lowReading
#print axioms Andreev.Bit.lowReading_apply
#print axioms Andreev.Bit.lowReading_onto
#print axioms Andreev.Bit.lowReading_row

end Andreev.Bit
