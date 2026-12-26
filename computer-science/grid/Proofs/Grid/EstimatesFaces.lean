import Grid.EstimatesTail
import Grid.EstimatesUniform

/-!
# Appendix C.3. First-order inclusion and exclusion

A finite sample space can be encoded by natural numbers. The event sets
below do not need to be disjoint or to have distinct supports. Thus they
can also handle a pair of opposite faces on a degenerate axis.
-/

namespace Grid.Estimates
open Finset

def mass (D : ℚ) (s : Finset ℕ) : ℚ := (s.card : ℚ) / D

theorem union_mass {D : ℚ} (hD : 0 < D) {ι : Type} (s : Finset ι)
    (A : ι → Finset ℕ) :
    mass D (s.biUnion A) ≤ ∑ i ∈ s, mass D (A i) := by
  simp only [mass, ← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) hD.le

theorem mass_pair (D : ℚ) (a b : Finset ℕ) :
    mass D (a ∪ b) + mass D (a ∩ b) = mass D a + mass D b := by
  simp only [mass,div_add_div_same,← Nat.cast_add,card_union_add_card_inter]

theorem union_remainder {D K : ℚ} (hD : 0 < D) (hK : 0 ≤ K) {ι : Type}
    (s : Finset ι) (A : ι → Finset ℕ)
    (hpair : ∀ i j, i ≠ j → mass D (A i ∩ A j) ≤ K) :
    (∑ i ∈ s, mass D (A i)) - mass D (s.biUnion A) ≤ (s.card:ℚ)^2*K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    have h : mass D (A a ∩ s.biUnion A) ≤ s.card*K := by
      rw [inter_biUnion]
      apply (union_mass hD s _).trans
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun j hj => hpair a j (by
        intro he; exact ha (he.symm ▸ hj)))
    rw [sum_insert ha, biUnion_insert, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
    linarith only [mass_pair D (A a) (s.biUnion A), ih,h,hK,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) s.card) hK]

/-- The probability of a missed face for each of the d axes. -/
def faceSum {d : ℕ} (f : Fin d → ℕ) (z : ℚ) := ∑ i, z^(f i)

theorem faceSum_range {d t : ℕ} {f : Fin d → ℕ} (h : ∀ i, t ≤ f i)
    (he : ∃ i, f i = t) {z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z^t ≤ faceSum f z ∧ faceSum f z ≤ d*z^t := by
  obtain ⟨i,hi⟩ := he
  constructor
  · have hh : z^(f i) ≤ faceSum f z :=
      single_le_sum (f:=fun i => z^(f i)) (fun _ _ => pow_nonneg hz _) (mem_univ i)
    rwa [hi] at hh
  · have hh := sum_le_card_nsmul univ (fun i => z^(f i)) (z^t)
      (fun i _ => pow_le_pow_of_le_one hz hz' (h i))
    simpa [nsmul_eq_mul,faceSum] using hh

theorem compare_faces {d t : ℕ} {f : Fin d → ℕ} (h : ∀ i, t ≤ f i) :
    faceSum f (1/3) ≤ lam t * faceSum f beta := by
  unfold faceSum lam
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [show (1/3:ℚ) = (1/2)*beta by norm_num [beta], mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (h i)) (pow_nonneg betaPos.le _)

/-- Finite data for a list of m events. The sum of individual event
probabilities is S and the union has probability U. Each pair of events
forces a condition on at least E cells. -/
structure Events (m E : ℕ) (z S U : ℚ) where
  D : ℚ
  pos : 0 < D
  A : Fin m → Finset ℕ
  individual : (∑ i, mass D (A i)) = S
  total : mass D (univ.biUnion A) = U
  pair : ∀ i j, i ≠ j → ∃ k : ℕ, E ≤ k ∧ mass D (A i ∩ A j) = z^k

theorem Events.bounds {m E : ℕ} {z S U : ℚ} (e : Events m E z S U)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : 0 ≤ S-U ∧ S-U ≤ (m:ℚ)^2*z^E := by
  constructor
  · have h := union_mass e.pos univ e.A
    rw [e.total, e.individual] at h
    exact sub_nonneg.mpr h
  · have h : ∀ i j, i ≠ j → mass e.D (e.A i ∩ e.A j) ≤ z^E := by
      intro i j h
      obtain ⟨k,hk,hp⟩ := e.pair i j h
      rw [hp]
      exact pow_le_pow_of_le_one hz hz' hk
    have h₁ := union_remainder e.pos (pow_nonneg hz E) univ e.A h
    rw [e.individual, e.total] at h₁
    simpa using h₁

/-- Per-axis loss from a single shortening compared to the full
labellings on that shortened box. Each of at most 2d faces misses a
prescribed colour only after forcing at least E cells in all. -/
structure Shortening (d E : ℕ) (z target actual : ℚ) where
  missed : Fin (2*d) → ℚ
  loss : 0 ≤ target-actual ∧ target-actual ≤ ∑ j, missed j
  bound : ∀ j, ∃ k : ℕ, E ≤ k ∧ missed j ≤ z^k

theorem shortening_sum {d E : ℕ} {f : Fin d → ℕ} {z : ℚ} {single : Fin d → ℚ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (h : ∀ i, Shortening d E z (z^(f i)) (single i)) :
    0 ≤ faceSum f z - (∑ i, single i) ∧
    faceSum f z - (∑ i, single i) ≤ 2*(d:ℚ)^2*z^E := by
  rw [faceSum, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun i _ => (h i).loss.1
  have hh : ∀ i, z^(f i)-single i ≤ (2*d:ℚ)*z^E := by
    intro i
    apply (h i).loss.2.trans
    have hu := sum_le_card_nsmul univ (h i).missed (z^E) (by
      intro j _
      obtain ⟨k,hk,hm⟩ := (h i).bound j
      exact hm.trans (pow_le_pow_of_le_one hz hz' hk))
    simpa [nsmul_eq_mul] using hu
  have hu := sum_le_card_nsmul univ (fun i => z^(f i)-single i) ((2*d:ℚ)*z^E)
    (fun i _ => hh i)
  simp only [card_univ, Fintype.card_fin,nsmul_eq_mul] at hu
  linarith only [hu]

end Grid.Estimates
