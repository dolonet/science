import RateChoice
import RateFind

namespace Andreev.Bit

/-- The order search needs only a coarse integer polynomial as a loop bound.
The first hit satisfies the sharper exponent for each positive slack. -/
theorem sharp_order {κ γ : ℝ} (pos : 0 < min κ (γ-1/2)) {p : ℕ} (hp : p.Prime)
    {G : ℕ → Prop} (kind : OrderKind p G) (B : ℕ) {k : ℕ → ℕ}
    (law : ∀ q, B < q → G q → (q:ℝ)^κ ≤ (k q:ℝ) ∧ (q:ℝ)^γ ≤ (q:ℝ)-k q)
    (cap : WordTime marks (fun q => marks (k q))) :
    let τ := min κ (γ-1/2)
    ∃ (N : ℕ) (r : {s : ℕ // N ≤ s} → ℕ),
      WordTime (fun i => marks i.val) (marks ∘ r) ∧
      (∀ i, B < r i ∧ G (r i) ∧ RateCheck 194016000000 i.val (r i) (k (r i)) ∧
         194016000000 * (i.val:ℝ) * Real.logb 2 (r i) ≤ highMargin (r i) (k (r i)) ∧
         ∀ q, B < q → G q → RateCheck 194016000000 i.val q (k q) → r i ≤ q) ∧
      ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ i.val →
        (r i:ℝ) ≤ ((i.val:ℝ)+2)^(1/τ+δ) := by
  intro τ
  obtain ⟨_,_,wit⟩ := order_witness pos hp kind B law
  obtain ⟨N,first⟩ := wit 1 zero_lt_one
  obtain ⟨d,hd⟩ := exists_nat_ge (1/τ+1)
  let I := {s : ℕ // N ≤ s}
  let x (i : I) := marks i.val
  let U (i : I) := (i.val+2)^d
  have size := WordTime.self x
  have upper : WordTime x (marks ∘ U) := by
    simpa only [U,Function.comp_def,Polynomial.eval_pow,Polynomial.eval_X] using
      (size.add (WordTime.fixed x (marks 2))).poly (Polynomial.X ^ d)
  have ex (i : I) : ∃ q ≤ U i, B < q ∧ G q ∧ RateCheck 194016000000 i.val q (k q) := by
    obtain ⟨q,hb,hg,ok,_,le⟩ := first i.val i.property
    refine ⟨q,?_,hb,hg,ok⟩
    have grow := le.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith [(Nat.cast_nonneg (α := ℝ) i.val)]) hd)
    rw [Real.rpow_natCast] at grow
    change q ≤ (i.val+2)^d
    exact_mod_cast grow
  have result : ∃ r : I → ℕ, WordTime x (marks ∘ r) ∧ ∀ i, r i ≤ U i ∧
      B < r i ∧ G (r i) ∧ RateCheck 194016000000 i.val (r i) (k (r i)) ∧
      ∀ q, B < q → G q → RateCheck 194016000000 i.val q (k q) → r i ≤ q := by
    rcases kind with rfl|rfl
    · exact WordTime.rateFindPrime size upper cap ex
    · exact WordTime.rateFindPower hp size upper cap ex
  obtain ⟨r,time,yes⟩ := result
  refine ⟨N,r,time,?_,?_⟩
  · intro i
    obtain ⟨_,above,shape,ok,least⟩ := yes i
    exact ⟨above,shape,ok,highMargin_of_rateCheck ok,least⟩
  · intro δ hδ
    obtain ⟨M,ok⟩ := wit δ hδ
    refine ⟨M,?_⟩
    intro i hi
    obtain ⟨q,hb,hg,hit,_,le⟩ := ok i.val hi
    exact (Nat.cast_le.mpr ((yes i).2.2.2.2 q hb hg hit)).trans le

#print axioms sharp_order

end Andreev.Bit
