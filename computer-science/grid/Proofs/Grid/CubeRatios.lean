import Grid.Cubes
import Grid.Decay
/-! Normalized errors from all boxes other than the unit template. -/
namespace Grid.Cube
open Finset Estimates
noncomputable def c (d : ℕ) := counts (side d)
noncomputable def many (d : ℕ) := (c d).r-1+mu (2*width d)
noncomputable def num (d : ℕ) := (c d).g - gx (side d)
noncomputable def diff (d : ℕ) := (c d).r-(c d).a
def main (d : ℕ) := 2*rho (2*width d)

theorem width_pos (d : ℕ) : 1 ≤ width d := Nat.one_le_of_lt (by unfold width; positivity)
theorem twopos (d : ℕ) : 1 < volume (side d) := by
  rw [size]; have := width_pos d; omega

theorem unit_formula (t : ℕ) :
    2*((2:ℚ)^(2*t)-2)/3^(2*t) = 2*rho (2*t) - 4*mu (2*t) := by
  rw [rho,beta,mu,div_pow,div_pow,one_pow]
  ring

theorem middle_formula (t : ℕ) :
    ((2*t:ℕ):ℚ)*3^(t+2)/3^(2*t) = 18*t*mu t := by
  rw [mu,div_pow,one_pow,pow_add,two_mul t,pow_add]
  push_cast
  field_simp
  ring

theorem partial_bound (d : ℕ) :
    -(4*mu (width d)) ≤ diff d - main d ∧
    diff d - main d ≤ 18*width d*mu (width d) := by
  have h := partial_count d
  dsimp only at h
  rw [size,unit_formula,middle_formula] at h
  have h₁ := decay (width d)
  have h₂ : 0 ≤ mu (2*width d) := by unfold mu; positivity
  unfold diff main c
  constructor <;> linarith only [h.1,h.2,h₁,h₂]

theorem full_bound (d : ℕ) :
    0 ≤ 1 - (c d).a ∧ 1 - (c d).a ≤ (width d:ℚ)*mu (width d) := by
  have h := lower_events (positive d) 0 (fun _ => le_rfl) (by change 2 ≤ (2:ℕ); decide)
  refine ⟨h.positive,(le_of_sub_nonneg (h.bounds (by norm_num) (by norm_num)).1).trans ?_⟩
  simp only [faceSum,area_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (width_le d)) (by positivity)

theorem numerator (d : ℕ) :
    0 ≤ num d ∧ num d ≤ 2*width d*mu (width d) := by
  have h := (sample_ratios (positive d) (twopos d)).1
  unfold num c
  rw [← h]
  refine ⟨by positivity,?_⟩
  have hh := (numerator_bound d).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hv : ((sample (screen (side d)) ∩ good (screen (side d))).card:ℚ) ≤
      (volume (side d):ℚ)*3^width d := by exact_mod_cast hh
  refine (div_le_div_of_nonneg_right hv (by positivity : (0:ℚ) ≤ 3^volume (side d))).trans ?_
  rw [size,mu,div_pow,one_pow,two_mul (width d),pow_add]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem common_bound (d : ℕ) :
    |diff d - main d| ≤ 20*width d*mu (width d) ∧
    |many d - main d| ≤ 20*width d*mu (width d) ∧
    |num d - 0| ≤ 20*width d*mu (width d) := by
  have h := partial_bound d
  have ha := full_bound d
  have hg := numerator d
  have hm := decay (width d)
  have h₁ : 0 ≤ mu (2*width d) := by unfold mu; positivity
  have h₂ : mu (width d) ≤ (width d:ℚ)*mu (width d) :=
    le_mul_of_one_le_left (by unfold mu; positivity) (by exact_mod_cast width_pos d)
  have he : many d = diff d - (1 - (c d).a) + mu (2*width d) := by unfold many diff; ring
  rw [he,abs_le,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h.1,h.2,ha.1,ha.2,hg.1,hg.2,hm,h₁,h₂]

end Grid.Cube
