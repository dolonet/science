import ShortVerifier
import ReadTours
import PointField

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts Andreev.Network Andreev.Projection DG29.NW
open Andreev.Bit DG285.HCProjection
open scoped Classical

theorem fitting_count {K V : Type} [Field K] [Fintype K] [Fintype V] [DecidableEq V]
    {k n s : ℕ} (root : V) (c : RawCircuit n s) (t : ReadableTable K k c.accepted)
    (acceptedTours : {x // c.accepted x} ≃ Tours root)
    [Fintype {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true}] :
    Fintype.card {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true} =
      (Fintype.card V - 1).factorial := by
  exact (Fintype.card_congr (t.equiv.trans acceptedTours)).trans (tours_card root)

theorem floor_budget {A B : ℝ} (hA : 0 < A) (hB : 4*A ≤ B) :
    let m := ⌊(1 / Real.sqrt A) * Real.sqrt B⌋₊
    2 ≤ m ∧ A * (m : ℝ)^2 ≤ B := by
  intro m
  have Bpos : 0 ≤ B := by linarith
  have hx : (1 / Real.sqrt A) * Real.sqrt B = Real.sqrt (B / A) := by
    rw [Real.sqrt_div Bpos, one_div, mul_comm, div_eq_mul_inv]
  change 2 ≤ ⌊(1 / Real.sqrt A) * Real.sqrt B⌋₊ ∧ A * (m : ℝ)^2 ≤ B
  constructor
  · rw [hx, Nat.le_floor_iff (by positivity)]
    norm_num
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact (le_div_iff hA).2 (by norm_num; exact hB)
  · have hm : (m : ℝ) ≤ Real.sqrt (B / A) := by
      dsimp [m]
      rw [hx]
      exact Nat.floor_le (by positivity)
    have hsq : (m : ℝ)^2 ≤ B/A := by
      rw [← Real.sq_sqrt (show 0 ≤ B/A by positivity)]
      simpa only [pow_two] using mul_self_le_mul_self (by positivity) hm
    calc
      A * (m : ℝ)^2 ≤ A * (B/A) := mul_le_mul_of_nonneg_left hsq hA.le
      _ = B := by field_simp

theorem cycle_room :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K R : Type) [Field K] [Fintype K] [Field R] (k i : ℕ),
      k < Fintype.card K →
      A * ((i : ℝ) + 2)^2 ≤ pointBound (Fintype.card K) k →
      SimpleProjection R (nisanWigderson K R k) (HC R i) := by
  refine ⟨48504000000 * 100000000000, by norm_num, ?_⟩
  intro K R _ _ _ k i below budget
  obtain ⟨d,B,a,s,c,size,layout,e,read⟩ := quadratic_verifier (i+1) (0 : Fin (i+2))
  let C := 100000000000 * (i+2)^2
  have two : 2 ≤ C := by
    have h : 0 < (i+2)^2 := by positivity
    dsimp only [C]
    omega
  have room : (48504000000 : ℝ) * C ≤ pointBound (Fintype.card K) k := by
    dsimp only [C]
    push_cast
    simpa only [mul_assoc] using budget
  obtain ⟨t⟩ := point_field two c size K below room
  exact projection_from_tours (R := R) (0 : Fin (i+2)) c t layout e read

theorem pointwise_floor :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K R : Type) [Field K] [Fintype K] [Field R] (k : ℕ),
      k < Fintype.card K →
      4*A ≤ pointBound (Fintype.card K) k →
      let m := ⌊(1 / Real.sqrt A) * Real.sqrt (pointBound (Fintype.card K) k)⌋₊
      2 ≤ m ∧ SimpleProjection R (nisanWigderson K R k) (HC R (m-2)) := by
  obtain ⟨A, hA, room⟩ := cycle_room
  refine ⟨A,hA,?_⟩
  intro K R _ _ _ k below hB m
  have ⟨hm, budget⟩ := floor_budget hA hB
  refine ⟨hm, room K R k (m-2) below ?_⟩
  have left : ((m-2 : ℕ) : ℝ) + 2 = m := by
    exact_mod_cast (Nat.sub_add_cancel hm)
  rwa [left]

#print axioms fitting_count
#print axioms floor_budget
#print axioms cycle_room
#print axioms pointwise_floor

end Andreev.ShortTour
