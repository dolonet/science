import ChooseSquare
import OddJohnson
import OddPreset
import UpperCatalogue

namespace Andreev.Cost

open DG285.Plane Andreev.Bit

/-- A common odd prime square for all separate tables of a given size. -/
theorem square_separate :
    ∃ D : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ((p^2 : ℕ) : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        ∀ K : Type, [Field K] → [Fintype K] → Fintype.card K = p^2 →
          AllSingle K (johnson (p^2)) s := by
  let C := (2 : ℕ)^67
  let A := 32 * (C + 1)^2
  have pos : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  refine ⟨32*A, by omega, ?_⟩
  intro s hs
  have two : 2 ≤ s := by omega
  obtain ⟨p,hp,lower,upper,small⟩ := choose_square pos hs
  have low : (32 : ℝ) * (C + 1 : ℝ)^2 * s^2 * Real.logb 2 s ≤ ((p^2 : ℕ) : ℝ) := by
    simpa only [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using lower
  obtain ⟨room,cap,gap⟩ := odd_johnson two low small
  have scale : 1600000 * s ≤ C * s := Nat.mul_le_mul_right _ (by decide)
  refine ⟨p,hp,by omega,?_,?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using upper
  · intro K field finite card n m c hm
    letI : Fact p.Prime := ⟨hp⟩
    exact OddPack.single_table (p := p) (a := 1) (Or.inl rfl) card c two hm
      (by rw [pow_one]; exact room) (scale.trans cap) (by rw [card]; exact scale.trans gap)

/-- One field and one table per size, with a single symbol per data and switch label. -/
theorem square_universal :
    ∃ D B N : ℕ, 0 < D ∧ ∀ s : ℕ, N ≤ s →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ((p^2 : ℕ) : ℝ) ≤ D * (s : ℝ)^2 * (Real.logb 2 s)^3 ∧
        ∀ K : Type, [Field K] → [Fintype K] → Fintype.card K = p^2 →
          ∃ (b : ℕ) (t : Catalogue K (johnson (p^2)) s b B),
            (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
            t.SingleData ∧ t.SingleSwitches := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨D₀,hD₀,common⟩ := square_separate
  refine ⟨D₀ * (12 * u.factor^2 + 1), u.linear, D₀ + 2 * u.factor + 2,
    Nat.mul_pos hD₀ (by positivity), ?_⟩
  intro s hs
  have two : 2 ≤ s := by omega
  let size : CircuitSize := ⟨s,two⟩
  have hD : D₀ ≤ u.gates size := Nat.le_trans (by omega : D₀ ≤ s) (u.lower size)
  obtain ⟨p,hp,odd,fieldBound,allSingle⟩ := common (u.gates size) hD
  refine ⟨p,hp,odd,?_,?_⟩
  · have growth := gate_growth u size (show 2 * u.factor ≤ s by omega)
    change (u.gates size : ℝ)^2 * Real.logb 2 (u.gates size) ≤
      12 * (u.factor : ℝ)^2 * (s : ℝ)^2 * (Real.logb 2 s)^3 at growth
    have logNonneg : 0 ≤ Real.logb 2 (s : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ s by omega))
    rw [mul_assoc] at fieldBound
    refine fieldBound.trans ((mul_le_mul_of_nonneg_left growth (Nat.cast_nonneg D₀)).trans ?_)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D₀)
      (mul_nonneg (sq_nonneg (s : ℝ)) (pow_nonneg logNonneg 3))]
  · intro K field finite card
    obtain ⟨w,one⟩ := allSingle K card (u.circuit size) (Nat.le_refl _)
    obtain ⟨t,data,switches⟩ := single_catalogue u size w one
    obtain ⟨lo,hi⟩ := trace_real_count two (programCount_lower size)
      ((u.count size).trans (Nat.mul_le_mul_right _ (by decide)))
    exact ⟨programCount size,t,lo,hi,data,switches⟩

#print axioms square_separate
#print axioms square_universal

end Andreev.Cost
