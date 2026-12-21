import RateScale

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- Order selection with the two logarithms of the universal construction. -/
theorem sharp_family {κ γ : ℝ} (pos : 0 < min κ (γ-1/2)) {p : ℕ} (hp : p.Prime)
    {G : ℕ → Prop} (kind : OrderKind p G) (B : ℕ) {k : ℕ → ℕ}
    (law : ∀ q, B < q → G q → (q:ℝ)^κ ≤ (k q:ℝ) ∧ (q:ℝ)^γ ≤ (q:ℝ)-k q)
    (cap : WordTime marks (fun q => marks (k q))) :
    let τ := min κ (γ-1/2)
    ∃ (u : UniversalFamily) (N : ℕ) (r : {s : ℕ // N ≤ s} → ℕ),
      OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) ∧
      WordTime (fun i => marks i.val) (marks ∘ r) ∧
      (∀ i, B < r i ∧ G (r i) ∧ k (r i) < r i ∧
        ∀ s : CircuitSize, s.val = i.val →
        ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = r i →
          Nonempty (ReadableTable K (k (r i)) (u.circuit s).accepted)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ i.val →
        (r i:ℝ) ≤ ((i.val:ℝ)+2)^(1/τ+δ)) ∧
      ∀ {I : Type} (s : I → WideFamily u) (big : ∀ i, N ≤ (s i).size.val),
        (∀ i, Q (s i).f = r ⟨(s i).size.val,big i⟩) →
        (∀ i, (s i).k = k (Q (s i).f)) →
        ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w := by
  intro τ
  obtain ⟨u,C,hC,prog,tables,_,timed⟩ := high_theorem
  obtain ⟨N,r,find,ok,bound⟩ := rate_search pos hp kind B law cap C hC
  refine ⟨u,N,r,prog,find,?_,bound,?_⟩
  · intro i
    obtain ⟨above,shape,below,room⟩ := ok i
    refine ⟨above,shape,below,?_⟩
    intro s hs K _ _ card
    apply (tables K (k (r i)) (by rwa [card])).2 s
    rw [programScale,hs,card]
    exact room
  · intro I s big ord degree
    apply timed
    intro i
    rw [degree i,ord i]
    exact (ok ⟨_,big i⟩).2.2.2

#print axioms sharp_family

end Andreev.Bit
