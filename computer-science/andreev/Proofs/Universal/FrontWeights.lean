import PacketValues

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  [DecidableEq K] (g : Front a)

theorem Front.data_unique (v : V → K) : ∃! p, g.Data v p := by
  classical
  let values (z : K) : K :=
    if h : ∃ i, a.x i = z then nodalSlope g.A z * v (Classical.choose h) else 0
  have atSite (i : V) : values (a.x i) = nodalSlope g.A (a.x i) * v i := by
    have hi : ∃ j, a.x j = a.x i := ⟨i, rfl⟩
    exact (dif_pos hi).trans (congrArg (fun j => nodalSlope g.A (a.x i) * v j)
      (a.inj (Classical.choose_spec hi)))
  have offSite (z : K) (hz : ∀ i, a.x i ≠ z) : values z = 0 :=
    dif_neg fun ⟨i, hi⟩ => hz i hi
  obtain ⟨p, hp, unique⟩ := interpolate_unique g.A values
  refine ⟨p, ⟨hp.1, fun i => (hp.2 _ (g.cover i)).trans (atSite i),
    fun z hz hi => (hp.2 z hz).trans (offSite z hi)⟩, ?_⟩
  intro f hf
  refine unique f ⟨hf.1, ?_⟩
  intro z hz
  by_cases hs : ∃ i, a.x i = z
  · obtain ⟨i, rfl⟩ := hs
    exact (hf.2.1 i).trans (atSite i).symm
  · have hn (i : V) : a.x i ≠ z := fun hi => hs ⟨i, hi⟩
    exact (hf.2.2 z hz hn).trans (offSite z hn).symm

theorem Front.data_eval {v : V → K} {p : K[X]} (h : g.Data v p) {z : K}
    (hz : z ∉ g.A) : p.eval z = ∑ i : V, v i * g.weight z i := by
  let e : V ↪ K := ⟨a.x, a.inj⟩
  let term (u : K) : K := p.eval u / ((z - u) * nodalSlope g.A u)
  have sites : univ.map e ⊆ g.A := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact g.cover i
  have others (u : K) (hu : u ∈ g.A) (hn : u ∉ univ.map e) : term u = 0 := by
    have noSite (i : V) : a.x i ≠ u :=
      fun hi => hn (mem_map.mpr ⟨i, mem_univ _, hi⟩)
    simp only [term, h.2.2 u hu noSite, zero_div]
  rw [off_nodes g.A h.1 hz]
  change nodalValue g.A z * (∑ u ∈ g.A, term u) = _
  rw [← sum_subset sites others, sum_map, mul_sum]
  apply sum_congr rfl
  intro i _
  change nodalValue g.A z * (p.eval (a.x i) /
    ((z - a.x i) * nodalSlope g.A (a.x i))) = _
  rw [h.2.1 i, mul_comm (nodalSlope g.A (a.x i)),
    mul_div_mul_right _ _ (nodalSlope_ne_zero g.A (a.x i))]
  simp only [Front.weight, div_eq_mul_inv]
  ac_rfl

theorem Front.data_fixed {v : V → K} {p : K[X]} (h : g.Data v p)
    (fix : ∀ i, q.σ (v i) = v i) : ∀ z, p.eval (q.σ z) = q.σ (p.eval z) := by
  apply q.fixed_interp h.1
  intro z hz
  rw [g.fixed z hz]
  by_cases hs : ∃ i, a.x i = z
  · obtain ⟨i, rfl⟩ := hs
    rw [h.2.1 i, map_mul, g.scale_fixed i, fix i]
  · have hn (i : V) : a.x i ≠ z := fun hi => hs ⟨i, hi⟩
    rw [h.2.2 z hz hn, map_zero]

#print axioms Andreev.Subfield.Front.data_unique
#print axioms Andreev.Subfield.Front.data_eval
#print axioms Andreev.Subfield.Front.data_fixed

end Andreev.Subfield
