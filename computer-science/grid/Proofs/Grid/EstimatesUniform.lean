import Grid.EstimatesTransverse

/-!
# Appendix C.1. From the finite counting decomposition to Theorem 12

Counts in this file are divided by 2^n (v, i) or 3^n (a, r, g).
The decomposition is an explicit hypothesis. Its summands and the exponents
in each face bound are specified before the uniform estimates are applied.
-/

namespace Grid.Estimates
open Finset
def lam (t : ℕ) : ℚ := (1/2:ℚ)^t
def mu (t : ℕ) : ℚ := (1/3:ℚ)^t
def rho (t : ℕ) : ℚ := beta^t

theorem lamBounds {t : ℕ} (ht : 1 ≤ t) : 0 < lam t ∧ lam t ≤ 1/2 := by
  constructor
  · unfold lam; positivity
  · simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) ht

theorem muBounds {t : ℕ} (ht : 1 ≤ t) : 0 < mu t ∧ mu t ≤ 1/3 := by
  constructor
  · unfold mu; positivity
  · simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num) ht

theorem rhoBounds {t : ℕ} (ht : 1 ≤ t) : mu t ≤ rho t ∧ rho t ≤ beta := by
  constructor
  · exact pow_le_pow_left (by norm_num) (by norm_num [beta]) _
  · simpa only [pow_one] using pow_le_pow_of_le_one betaPos.le betaLt.le ht

/-- At least two layers. The first and last prescribed layers must both
contain black. If they coincide there is only one possible failure. -/
def twoLayers (n : ℕ) (u v : ℚ) : ℚ :=
  (1-v)^2 * (∑ j ∈ range n, u^j) + (1-v)*u^n

theorem twoLayers_exact (n : ℕ) {u v : ℚ} (hu : u < 1) :
    twoLayers n u v = (1-v)^2/(1-u) + ((1-v)*(v-u)/(1-u))*u^n := by
  unfold twoLayers
  rw [patches hu]
  field_simp [show 1-u ≠ 0 by linarith]
  ring

theorem twoLayers_error (n : ℕ) {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ beta) :
    0 ≤ twoLayers n u v - (1-v)^2/(1-u) ∧
      twoLayers n u v - (1-v)^2/(1-u) ≤ beta^(n+1) := by
  have hv1 := hv.trans_lt betaLt
  have hu1 := huv.trans_lt hv1
  rw [twoLayers_exact n hu1, add_sub_cancel_left, pow_succ']
  have hu' := sub_pos.mpr hu1
  have hv' := sub_pos.mpr hv1
  have huv' := sub_nonneg.mpr huv
  constructor
  · positivity
  · apply mul_le_mul _ (pow_le_pow_left hu (huv.trans hv) _) (by positivity) betaPos.le
    rw [div_le_iff hu']
    exact mul_comm _ (v-u) ▸
      mul_le_mul (by linarith : v-u ≤ beta) (by linarith : 1-v ≤ 1-u)
        hv'.le betaPos.le

/-- Union bound on an indexed family of transverse faces. q counts
transverse non-singleton axes. -/
def faceBudget (N q : ℕ) (z : ℚ) := (q:ℚ) * z^(N*2^(q-1))

theorem faceBudget_le {N : ℕ} (hN : 2 ≤ N) (q : ℕ) {z : ℚ}
    (hz : 0 ≤ z) (hz' : z ≤ beta) : faceBudget N q z ≤ z^N := by
  cases q with
  | zero => simpa [faceBudget] using pow_nonneg hz N
  | succ k => simpa [faceBudget] using face_bound hN k hz hz'

structure Counts where
  v : ℚ
  i : ℚ
  a : ℚ
  r : ℚ
  g : ℚ

/-- A finite decomposition into longitudinal groups, transverse groups and
face losses. N = n+1 is the longest side and t the cross-section. -/
structure Decomposition (n t : ℕ) (c : Counts) where
  q : ℕ
  vi : Transverse (n+1) t
  vr : Transverse (n+1) t
  patch : c.i = (∑ j ∈ range (n+1), lam t ^ j) + vi.total
  search : c.r = (∑ j ∈ range (n+1), endpoints j * (mu t^j-mu t^(n+1))) + vr.total
  lowerBinary : 0 ≤ (1-lam t)-c.v ∧ (1-lam t)-c.v ≤ faceBudget (n+1) q (1/2)
  lowerTernary : 0 ≤ (1-mu t)-c.a ∧ (1-mu t)-c.a ≤ faceBudget (n+1) q (1/3)
  bothBlack : 0 ≤ twoLayers n (mu t) (rho t) - c.g ∧
    twoLayers n (mu t) (rho t) - c.g ≤ 2*faceBudget (n+1) q beta

structure Uniform (N t : ℕ) (c : Counts) (Ei Er : ℚ) : Prop where
  figures : -(1/2:ℚ)^N ≤ c.v - (1-lam t) ∧ c.v - (1-lam t) ≤ 0
  patches : c.i = (1-(lam t)^N)/(1-lam t)+Ei
  full : -(1/3:ℚ)^N ≤ c.a - (1-mu t) ∧ c.a - (1-mu t) ≤ 0
  searches : c.r = (1-mu t)*(1-(2*mu t)^N)/(1-2*mu t)+Er
  represented : |c.g - (1-rho t)^2/(1-mu t)| ≤ 2*beta^N
  patchError : 0 ≤ Ei ∧ Ei < 20*beta^N
  searchError : 0 ≤ Er ∧ Er < 20*beta^N
  row : t = 1 → Ei = 0 ∧ Er = 0

/-- The arithmetic implication in Theorem 12, with the dimension-free
constants of Appendix C.1. -/
theorem uniform_of_decomposition {n t : ℕ} {c : Counts}
    (hn : 2 ≤ n+1) (ht : 1 ≤ t) (d : Decomposition n t c) :
    Uniform (n+1) t c d.vi.total d.vr.total := by
  obtain ⟨hl,hl'⟩ := lamBounds ht
  obtain ⟨hm,hm'⟩ := muBounds ht
  obtain ⟨hmr,hr⟩ := rhoBounds ht
  constructor
  · have hb := faceBudget_le hn d.q (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num [beta])
    constructor <;> linarith only [d.lowerBinary.1, d.lowerBinary.2, hb]
  · rw [d.patch, patches (show lam t < 1 by linarith)]
  · have hb := faceBudget_le hn d.q (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta])
    constructor <;> linarith only [d.lowerTernary.1, d.lowerTernary.2, hb]
  · rw [d.search, longitudinal (show 2*mu t < 1 by linarith)]
  · have hb := faceBudget_le hn d.q betaPos.le le_rfl
    have hg := twoLayers_error n hm.le hmr hr
    rw [abs_le]
    constructor <;> linarith only [d.bothBlack.1, d.bothBlack.2, hb, hg.1, hg.2,
                                     pow_nonneg betaPos.le (n+1)]
  · exact ⟨d.vi.nonnegative, d.vi.upper hn⟩
  · exact ⟨d.vr.nonnegative, d.vr.upper hn⟩
  · rintro rfl
    exact ⟨d.vi.row, d.vr.row⟩

end Grid.Estimates
