import RateMargin
import RateRound
import RateDemand

namespace Andreev.Bit

def OrderKind (p : ℕ) (G : ℕ → Prop) : Prop :=
  G = Nat.Prime ∨ G = fun q => ∃ d : ℕ, 0 < d ∧ q = p^d

/-- Rounding and the integer test cost a constant factor at the stated threshold. -/
theorem order_witness {κ γ : ℝ} (pos : 0 < min κ (γ-1/2)) {p : ℕ} (hp : p.Prime)
    {G : ℕ → Prop} (kind : OrderKind p G) (B : ℕ) {k : ℕ → ℕ}
    (law : ∀ q, B < q → G q → (q:ℝ)^κ ≤ (k q:ℝ) ∧ (q:ℝ)^γ ≤ (q:ℝ)-k q) :
    let τ := min κ (γ-1/2)
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ∃ q : ℕ, B < q ∧ G q ∧ RateCheck 194016000000 s q (k q) ∧
        (q:ℝ) ≤ p * rateThreshold τ A s ∧ (q:ℝ) ≤ ((s:ℝ)+2)^(1/τ+δ) := by
  intro τ
  obtain ⟨A,hA,need⟩ := exists_rate_demand_bound τ pos 194016000000
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨N,pick⟩ := rateThreshold_round pos hA hp B (lt_min hδ zero_lt_one)
  refine ⟨max 2 N,?_⟩
  intro s hs
  obtain ⟨two,large⟩ := max_le_iff.mp hs
  have build (q : ℕ) (hq : 2 ≤ q) (hb : B < q) (hg : G q)
      (lo : rateThreshold τ A s ≤ q)
      (hi : (q:ℝ) ≤ ((s:ℝ)+2)^(1/τ+min δ 1)) :
      RateCheck 194016000000 s q (k q) ∧ (q:ℝ) ≤ ((s:ℝ)+2)^(1/τ+δ) := by
    have grow (v : ℝ) (hv : min δ 1 ≤ v) : (q:ℝ) ≤ ((s:ℝ)+2)^(1/τ+v) :=
      hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg (α := ℝ) s)])
        (add_le_add_left hv _))
    obtain ⟨l,r⟩ := law q hb hg
    exact ⟨rateCheck_of_rpow hq pos l r (need s q two hq lo (grow 1 (min_le_right _ _))),
      grow δ (min_le_left _ _)⟩
  obtain ⟨prime,power⟩ := pick s large
  rcases kind with rfl|rfl
  · obtain ⟨q,hq,hb,lo,b,hi⟩ := prime
    have v := build q hq.two_le hb hq lo hi
    exact ⟨q,hb,hq,v.1,b,v.2⟩
  · obtain ⟨d,hd,hb,lo,b,hi⟩ := power
    have hq := hp.two_le.trans (Nat.le_self_pow hd.ne' p)
    have v := build _ hq hb ⟨d,hd,rfl⟩ lo hi
    exact ⟨_,hb,⟨d,hd,rfl⟩,v.1,b,v.2⟩

#print axioms order_witness

end Andreev.Bit
