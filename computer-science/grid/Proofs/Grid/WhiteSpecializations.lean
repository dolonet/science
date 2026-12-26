import Grid.WhitePadding

/-! The two exact evaluations immediately following the divisor sum. -/
namespace Grid.White
open Finset Longitudinal
variable {d : ℕ}

theorem cube_white_count (d : ℕ) :
    (invariantWhiteTables (screen (fun _ : Fin d => 2))).card =
      (figures (axes (Fin d)) (screen (fun _ : Fin d => 2))).card := by
  let n := fun _ : Fin d => (2 : ℤ)
  have hc : divisorCount 2 - 1 = 1 := by decide
  rw [rectangular_white_count (by intro _; decide),theorem10_figures]
  apply sum_bij (fun J _ => padded n J)
  · intro J _
    apply mem_screen.mpr
    intro i
    unfold padded
    split <;> change 1 ≤ _ ∧ _ ≤ (2:ℤ) <;> dsimp only [n] <;> omega
  · intro J _ K _ h
    ext i
    have e := congrFun h i
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [n,padded,hj,hk] at *
  · intro h hh
    refine ⟨univ.filter (fun i => h i = 2),mem_powerset.mpr (subset_univ _),?_⟩
    funext i
    have hb := mem_screen.mp hh i
    simp [padded,n]
    split <;> omega
  · intro J _
    rw [face_padding]
    simp [hc,n]

theorem row_white_count (n : ℕ) (hn : 2 ≤ n) :
    (invariantWhiteTables (screen (fun _ : Fin 1 => (n : ℤ)))).card =
      2^(n-2) + (divisorCount n - 1) := by
  let m := fun _ : Fin 1 => (n : ℤ)
  have he : padded m ∅ = rod (0 : Fin 1) 0 := by
    funext i; simp [padded,rod]
  have hu : padded m {0} = rod (0 : Fin 1) (n-1) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [padded,rod,m]
    omega
  have hp : (univ : Finset (Fin 1)).powerset = {∅,{0}} := by decide
  have hz : (univ : Finset (Fin 1)) = {0} := by decide
  rw [rectangular_white_count (by intro _; omega),hp,sum_insert (by decide),sum_singleton,
    face_padding,face_padding]
  simp only [show (fun _ : Fin 1 => (n : ℤ)) = m from rfl,he,hu,hz]
  simp [H_rod _ _ 2 (by decide),show n-1 ≠ 0 by omega,m,Nat.sub_sub,add_comm]

end Grid.White
