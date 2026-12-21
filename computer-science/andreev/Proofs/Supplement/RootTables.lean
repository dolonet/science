import RootEstimate
import RootOrder
import RankedZero
import CommonCatalogue

namespace Andreev.Cost

open DG285.ProgramCost DG285.Membership.FieldInput DG29.TraceControls Andreev.Bit

theorem root_lower :
    ∃ N : ℕ, ∀ {s : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s →
      Universal T ⌈Real.sqrt (Fintype.card K : ℝ)⌉₊ → s^2 ≤ 144 * Fintype.card K := by
  obtain ⟨N,hN,big⟩ := large_zero (1/2) (by norm_num)
  refine ⟨N,?_⟩
  intro s K _ _ _ S T hs hu
  obtain ⟨L,t,w,f,_,hm,hlog⟩ := big hs hu
  have sq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  apply root_estimate_ceil (hN.trans hs) sq
  have bound := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by exact_mod_cast hm : 0 < (Fintype.card (Choice L t w) : ℝ))
    (Nat.cast_le.mpr f.card_le_field_pow)
  rw [Nat.cast_pow, Real.logb_pow (by exact_mod_cast Fintype.card_pos :
    0 < (Fintype.card K:ℝ)), Nat.cast_add, Nat.cast_one] at bound
  linarith only [hlog,bound]

/-- At the ceiling of the square root, a quadratic field order suffices
for a single circuit and for a covering universal catalogue. -/
theorem root_upper :
    ∃ D B : ℕ, ∀ s : ℕ, 2 ≤ s →
      ∃ (m : ℕ) (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ)
        (t : Catalogue K ⌈Real.sqrt (Fintype.card K : ℝ)⌉₊ s b B),
        Fintype.card K = 4^m ∧ 4^m ≤ D*s^2 ∧
        AllSingle K ⌈Real.sqrt (Fintype.card K : ℝ)⌉₊ s ∧
        (s:ℝ)*Real.logb 2 s ≤ b ∧ (b:ℝ) ≤ 20480*s*Real.logb 2 s ∧
        t.SingleData ∧ ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true := by
  obtain ⟨C,B,_,sep,common⟩ := Compact.trace_theorem.{0}.1
  refine ⟨4*(C+2)^2,B,?_⟩
  intro s hs
  obtain ⟨m,hm,high,sz,below,cap,wide,gap⟩ := root_order C s hs
  obtain ⟨a,ha,hq,hk⟩ := input_of_four hm hs sz below
  letI := residueFintype a.f a.monic
  letI : CharP (AdjoinRoot a.f) 2 := binary_char_of_order ((input_card a).trans a.card)
  letI : Algebra Bit (AdjoinRoot a.f) := ZMod.algebra _ _
  have ok := at_input sep common.weaken a (by rw [ha,hq,hk]; exact wide)
    (by rw [ha,hq,hk]; exact gap)
  rw [ha,hk] at ok
  obtain ⟨single,r,small,lo,hi⟩ := ok
  obtain ⟨t,one,cover⟩ := trace_catalogue r small
  refine ⟨m,AdjoinRoot a.f,inferInstance,inferInstance,?_⟩
  rw [input_card a,hq,cap]
  exact ⟨_,t,rfl,high,single,lo,hi,one,cover⟩

#print axioms root_lower
#print axioms root_upper

end Andreev.Cost
