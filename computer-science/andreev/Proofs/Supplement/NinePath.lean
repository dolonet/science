import JumpBuild

namespace Andreev.Trace.Nine

open Polynomial Andreev.CubicFiber

variable {K : Type} [Field K]

theorem tau_add_one (c : K) : tau c (c + 1) = -(c ^ 2) := by
  rw [tau, show c - (c + 1) = -1 by ring, div_neg, div_one]

private theorem tau_ne_self [CharP K 3] {a z : K}
    (hza : z ≠ a) (hzneg : z ≠ -a) : tau a z ≠ z := by
  intro h
  have e := (div_eq_iff (sub_ne_zero.mpr hza.symm)).mp h
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hs : (z + a) ^ 2 = 0 := by
    linear_combination e + (a * z) * h3
  exact pow_ne_zero 2 (by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hzneg) hs

/-- Two distinct addresses lie in one scaled orbit and in distinct unscaled orbits. -/
theorem path [Fintype K] [CharP K 3] [Algebra (ZMod 3) K] {c : K}
    (hc : (minpoly (ZMod 3) c).natDegree = 9) :
    let x := c + 1
    let y := -(c ^ 2)
    c ≠ 0 ∧ x ≠ y ∧ y = tau c x ∧ y ≠ tau 1 x ∧ y ≠ tau 1 (tau 1 x) ∧
      ∀ z ∈ ({x, y} : Set K),
        z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ z ≠ c ∧ z ≠ -c ∧ tau 1 z ≠ z ∧ tau c z ≠ z := by
  dsimp only
  have low (p : (ZMod 3)[X]) (hm : p.Monic) (hd : p.natDegree ≤ 3) : aeval c p ≠ 0 := by
    intro e
    have hle := natDegree_le_of_dvd (minpoly.dvd (ZMod 3) c e) hm.ne_zero
    omega
  have hc₀ : c ≠ 0 := by
    have h := low X (by monicity!) (by compute_degree!)
    simpa [map_add, map_sub] using h
  have hx₀ : c + 1 ≠ 0 := by
    have h := low (X + 1) (by monicity!) (by compute_degree!)
    simpa [map_add, map_sub] using h
  have hc₁ : c - 1 ≠ 0 := by
    have h := low (X - 1) (by monicity!) (by compute_degree!)
    simpa [map_add, map_sub] using h
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hx₁ : c + 1 ≠ 1 := by simpa using hc₀
  have hx_neg_one : c + 1 ≠ -1 := by
    intro h
    apply hc₁
    linear_combination h - h3
  have hx_c : c + 1 ≠ c := by simp
  have hx_neg_c : c + 1 ≠ -c := by
    intro h
    apply hc₁
    linear_combination -h + c * h3
  have hy₀ : -(c ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc₀)
  have hy₁ : -(c ^ 2) ≠ 1 := by
    have hne : c ^ 2 + 1 ≠ 0 := by
      have h := low (X ^ 2 + 1) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    apply hne
    linear_combination -h
  have hy_neg_one : -(c ^ 2) ≠ -1 := by
    have hne : c ^ 2 - 1 ≠ 0 := by
      have h := low (X ^ 2 - 1) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    apply hne
    linear_combination -h
  have hy_c : -(c ^ 2) ≠ c := by
    have hne : c ^ 2 + c ≠ 0 := by
      have h := low (X ^ 2 + X) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    apply hne
    linear_combination -h
  have hy_neg_c : -(c ^ 2) ≠ -c := by
    have hne : c ^ 2 - c ≠ 0 := by
      have h := low (X ^ 2 - X) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    apply hne
    linear_combination -h
  have hxy : c + 1 ≠ -(c ^ 2) := by
    have hne : c ^ 2 + c + 1 ≠ 0 := by
      have h := low (X ^ 2 + X + 1) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    apply hne
    linear_combination h
  have hy_first : -(c ^ 2) ≠ tau 1 (c + 1) := by
    rw [tau, show 1 - (c + 1) = -c by ring]
    have hne : c ^ 3 - 1 ≠ 0 := by
      have h := low (X ^ 3 - 1) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    have e := (eq_div_iff (neg_ne_zero.mpr hc₀)).mp h
    apply hne
    linear_combination e
  have hy_second : -(c ^ 2) ≠ tau 1 (tau 1 (c + 1)) := by
    rw [tau_tau one_ne_zero hx₀ hx₁]
    have hne : c ^ 3 + c ^ 2 + c ≠ 0 := by
      have h := low (X ^ 3 + X ^ 2 + X) (by monicity!) (by compute_degree!)
      simpa [map_add, map_sub] using h
    intro h
    have e := (eq_div_iff hx₀).mp h
    apply hne
    linear_combination -e
  refine ⟨hc₀, hxy, (tau_add_one c).symm, hy_first, hy_second, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  obtain ⟨hz₀, hz₁, hz_neg_one, hz_c, hz_neg_c⟩ :
      z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ z ≠ c ∧ z ≠ -c := by
    rcases hz with rfl | rfl
    · exact ⟨hx₀, hx₁, hx_neg_one, hx_c, hx_neg_c⟩
    · exact ⟨hy₀, hy₁, hy_neg_one, hy_c, hy_neg_c⟩
  exact ⟨hz₀, hz₁, hz_neg_one, hz_c, hz_neg_c,
    tau_ne_self hz₁ hz_neg_one, tau_ne_self hz_c hz_neg_c⟩

#print axioms Andreev.Trace.Nine.tau_add_one
#print axioms Andreev.Trace.Nine.path

end Andreev.Trace.Nine
