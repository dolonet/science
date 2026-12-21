import RateBudget

namespace Andreev.Bit

theorem rate_scale {τ δ : ℝ} (pos : 0 < τ) (hd : 0 < δ) (C : ℕ) :
    ∃ B : ℕ, ∀ s : ℕ, B ≤ s →
      (((C*(s+2) : ℕ):ℝ)+2)^(1/τ+δ/2) ≤ ((s:ℝ)+2)^(1/τ+δ) := by
  let e := 1/τ+δ/2
  have he : 0 < e := by dsimp only [e];positivity
  have hδ : 0 < δ/2 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_gt ((((C:ℝ)+1)^e)^(δ/2)⁻¹)
  refine ⟨B,fun s hs => ?_⟩
  have h : (B:ℝ) ≤ s := by exact_mod_cast hs
  have constant : ((C:ℝ)+1)^e ≤ ((s:ℝ)+2)^(δ/2) := by
    calc
      _ = ((((C:ℝ)+1)^e)^(δ/2)⁻¹)^(δ/2) :=
        (Real.rpow_inv_rpow (by positivity) hδ.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
  calc
    _ ≤ (((C:ℝ)+1)*((s:ℝ)+2))^e := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    _ ≤ ((s:ℝ)+2)^(δ/2) * ((s:ℝ)+2)^e := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right constant (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < (s:ℝ)+2)]
      congr 1
      dsimp only [e]
      ring

theorem rate_search {κ γ : ℝ} (pos : 0 < min κ (γ-1/2)) {p : ℕ} (hp : p.Prime)
    {G : ℕ → Prop} (kind : OrderKind p G) (B : ℕ) {k : ℕ → ℕ}
    (law : ∀ q, B < q → G q → (q:ℝ)^κ ≤ (k q:ℝ) ∧ (q:ℝ)^γ ≤ (q:ℝ)-k q)
    (cap : WordTime marks (fun q => marks (k q))) (C : ℕ) (hc : 0 < C) :
    let τ := min κ (γ-1/2)
    ∃ (N : ℕ) (r : {s : ℕ // N ≤ s} → ℕ),
      WordTime (fun i => marks i.val) (marks ∘ r) ∧
      (∀ i, B < r i ∧ G (r i) ∧ k (r i) < r i ∧
        (C:ℝ) * (((i.val:ℝ)+2) * Real.logb 2 ((i.val:ℝ)+2)) * Real.logb 2 (r i) ≤
          highMargin (r i) (k (r i))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ i.val →
        (r i:ℝ) ≤ ((i.val:ℝ)+2)^(1/τ+δ) := by
  intro τ
  obtain ⟨N,r,time,valid,cost⟩ := sharp_order pos hp kind B law cap
  let I := {s : ℕ // N ≤ s}
  have large (s : ℕ) : s ≤ C*(s+2) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hc)
  let v (i : I) : I := ⟨C*(i.val+2),i.property.trans (large _)⟩
  let x (i : I) := marks i.val
  have init : WordTime x (fun i => marks (v i).val) :=
    (WordTime.fixed x (marks C)).mul ((WordTime.self x).add (WordTime.fixed x (marks 2)))
  refine ⟨N,r ∘ v,init.trans (time.reindex v),?_,?_⟩
  · intro i
    obtain ⟨gt,allowed,test,_⟩ := valid (v i)
    exact ⟨gt,allowed,rate_budget hc test⟩
  · intro δ hd
    obtain ⟨A,hA⟩ := cost (δ/2) (by positivity)
    obtain ⟨D,hD⟩ := rate_scale pos hd C
    refine ⟨max A D,fun i hi => ?_⟩
    obtain ⟨a,d⟩ := max_le_iff.mp hi
    exact (hA (v i) (a.trans (large _))).trans (hD i.val d)

#print axioms rate_scale
#print axioms rate_search

end Andreev.Bit
