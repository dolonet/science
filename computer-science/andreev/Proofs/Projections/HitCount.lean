import Reflection
import NormFiber
import SumFiber

namespace Andreev.Two

/-- The finite hits of a reflection form a translated norm fiber or a trace fiber,
according to whether the lower-left coefficient is nonzero or zero. -/
theorem hit_count_exact {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [DecidableEq K] [Algebra F K] (card : Fintype.card K = Fintype.card F ^ 2)
    (σ : K →+* K) (frob : ∀ t, σ t = t ^ Fintype.card F) (r : Reflection K)
    (ha : σ r.a = r.a) (hb : σ r.b = r.b) (hc : σ r.c = r.c) :
    (Finset.univ.filter (fun t : K => r.hits t (σ t))).card =
      if r.c = 0 then Fintype.card F else Fintype.card F + 1 := by
  by_cases hzero : r.c = 0
  · rw [if_pos hzero]
    have ha₀ : r.a ≠ 0 := by
      intro eq
      apply r.det
      simp [eq, hzero]
    have htrace (t : K) : r.hits t (σ t) ↔ t + σ t = -r.b / r.a := by
      unfold Reflection.hits
      rw [hzero, zero_mul, zero_sub, eq_div_iff ha₀]
      constructor <;> intro h <;> linear_combination h
    simpa only [htrace] using
      sum_fiber card σ frob (-r.b / r.a) (by rw [map_div₀, map_neg, hb, ha])
  · rw [if_neg hzero]
    have hnorm (t : K) : r.hits t (σ t) ↔
        (r.c * t - r.a) * σ (r.c * t - r.a) = r.a ^ 2 + r.b * r.c := by
      unfold Reflection.hits
      rw [map_sub, map_mul, hc, ha]
      constructor
      · intro h
        linear_combination -r.c * h
      · intro h
        have hmul : r.c * (r.a * t + r.b) = r.c * ((r.c * t - r.a) * σ t) := by
          linear_combination -h
        exact mul_left_cancel₀ hzero hmul
    rw [← norm_fiber card σ frob (r.a ^ 2 + r.b * r.c)
      (by rw [map_add, map_pow, map_mul, ha, hb, hc]) r.det]
    apply Finset.card_bij (fun t _ => r.c * t - r.a)
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnorm t).mp (Finset.mem_filter.mp ht).2⟩
    · intro t _ u _ eq
      apply mul_left_cancel₀ hzero
      linear_combination eq
    · intro z hz
      let t := (z + r.a) / r.c
      have ht : r.c * t - r.a = z := by
        dsimp [t]
        field_simp [hzero]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnorm t).mpr ?_⟩, ht⟩
      rw [ht]
      exact (Finset.mem_filter.mp hz).2

theorem hit_count {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [DecidableEq K] [Algebra F K] (card : Fintype.card K = Fintype.card F ^ 2)
    (σ : K →+* K) (frob : ∀ t, σ t = t ^ Fintype.card F) (r : Reflection K)
    (ha : σ r.a = r.a) (hb : σ r.b = r.b) (hc : σ r.c = r.c) :
    Fintype.card F ≤ (Finset.univ.filter (fun t : K => r.hits t (σ t))).card := by
  rw [hit_count_exact card σ frob r ha hb hc]
  split
  · exact le_rfl
  · exact Nat.le_succ _

#print axioms hit_count_exact
#print axioms hit_count

end Andreev.Two
