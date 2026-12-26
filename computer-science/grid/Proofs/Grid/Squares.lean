import Grid.Asymptotic
import Grid.EstimatesConsequences
/-! Specialization of Corollary 14 and first-order sharpness on a square. -/
namespace Grid
open Estimates Finset
namespace Rectangles
variable {d : ℕ} (R : Rectangles d)

theorem overall : Converges (fun j => (counts (R.size j)).g / (counts (R.size j)).r) 1 := by
  obtain ⟨_,_,_,hr,hg⟩ := growing_counts (d:=fun _ => d) R.size R.axis R.pos R.longest R.growth
  exact quotient_limit hg hr

theorem among_good :
    Equivalent (fun j => R.valid j / (counts (R.size j)).g) R.S := by
  have hg := (growing_counts (d:=fun _ => d) R.size R.axis R.pos R.longest R.growth).2.2.2.2
  have h := quotient_limit R.samples.1 hg
  have e : (fun j => R.valid j / (counts (R.size j)).g / R.S j) =
      fun j => R.valid j / R.S j / (counts (R.size j)).g := by
    funext j; ring
  rw [Equivalent,e]
  exact h

theorem failure :
    Equivalent (fun j => 1-(counts (R.size j)).g / (counts (R.size j)).r)
      (fun j => 2 * R.B j) := by
  have he : 0 ≤ errG d := by
    unfold errG gBound rBound pBound errPartial tailConstant
    positivity
  refine relative_decay R.growth (show 0 < errG d + 1 by linarith) (d:=max 2 d)
    (fun j _ => mul_pos (by norm_num) (R.B_pos j)) ?_
  intro j hj
  have h₁ := le_of_max_le_left hj
  have h₂ := le_of_max_le_right hj
  have D := faceData (R.pos j) (R.axis j) (R.longest j) (R.length h₁) h₂
  have hp := face_scale betaPos.le le_rfl D
  refine (first_correction D D.classes.2.2 le_rfl).trans ?_
  apply mul_le_mul (by linarith) _ (pow_nonneg betaPos.le _) (by linarith)
  exact hp.trans (mul_le_mul_of_nonneg_left (by linarith only [R.B_pos j] : R.B j ≤ 2*R.B j)
    (pow_nonneg betaPos.le _))

end Rectangles

namespace Square
def length (j : ℕ) : Fin 2 → ℤ := fun _ => (j:ℤ)+2
theorem sides (j : ℕ) (i : Fin 2) : area (length j) i = j+2 := by
  unfold area length
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  simp
  change ((↑(j+2:ℕ) : ℤ)).toNat = j+2
  rfl

def series : Rectangles 2 where
  size := length
  axis := fun _ => 0
  pos := fun j _ => by unfold length; omega
  longest := fun _ _ => le_rfl
  growth := fun k => ⟨k,fun j hj => by dsimp only; rw [sides]; omega⟩

theorem s (j : ℕ) : series.S j = 2*mu (j+2) := by
  simp [Rectangles.S,series,faceSum,sides,mu,nsmul_eq_mul]

theorem b (j : ℕ) : series.B j = 2*rho (j+2) := by
  simp [Rectangles.B,series,faceSum,sides,rho,nsmul_eq_mul]

theorem failure : Equivalent (fun j => 1-(counts (length j)).g / (counts (length j)).r)
    (fun j => 4*rho (j+2)) := by
  have e : (fun j => 4*rho (j+2)) = (fun j => 2*series.B j) := by
    funext j; rw [b]; ring
  rw [e]; exact series.failure

theorem sharp : Equivalent (fun j => series.valid j / series.movable j)
    (fun j => (1/2:ℚ)^(j+2+1)) := by
  have e : (fun j => (1/2:ℚ)^(j+2+1)) = (fun j => series.S j/(2*series.B j)) := by
    funext j
    rw [s,b,mu,rho,pow_succ,show (1:ℚ)/3 = 1/2 * beta by norm_num [beta],mul_pow]
    have := betaPos
    field_simp
    ring
  rw [e]; exact series.conditional

theorem among_good : Equivalent (fun j => series.valid j / (counts (length j)).g)
    (fun j => 2*mu (j+2)) := by
  rw [← show series.S = (fun j => 2*mu (j+2)) from funext s]
  exact series.among_good

end Square
end Grid
