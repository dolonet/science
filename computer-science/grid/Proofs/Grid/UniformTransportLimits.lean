import Grid.UniformTransportMass

/-! Corollary 14 on the original rectangular presentations. The number
of omitted axes can vary with no bound. -/
namespace Grid.UniformTransport
open Finset Estimates

structure PaddedRectangles where
  dim : ℕ → ℕ
  size : (j : ℕ) → Fin (dim j) → ℤ
  axis : (j : ℕ) → Fin (dim j)
  sides : ∀ j i, 1 ≤ size j i
  longest : ∀ j i, size j i ≤ size j (axis j)
  nonunit_axis : ∀ j, 1 < size j (axis j)
  growth : Grows (fun j => area (size j) (axis j))

namespace PaddedRectangles
variable (R : PaddedRectangles)

def filtered : GrowingRectangles where
  dim j := UniformTransport.dim (R.size j)
  size j := compact (R.size j)
  axis j := active (R.size j) (R.nonunit_axis j)
  sides j := compact_sides (R.size j)
  longest j i := by
    change R.size j (axisIndex (R.size j) i) ≤ compact (R.size j) (active _ (R.nonunit_axis j))
    rw [compact,active_val]
    exact R.longest j _
  growth := by
    have e (j) := area_eq (R.size j) (R.sides j) (R.nonunit_axis j)
    simpa only [← e] using R.growth

def S (j : ℕ) := activeFaceSum (R.size j) (1/3)
def B (j : ℕ) := activeFaceSum (R.size j) beta

theorem corollary14_masses :
    Equivalent (fun j => (counts (R.size j)).g-gx (R.size j)) R.S ∧
    Equivalent (fun j => (counts (R.size j)).r-gx (R.size j)-mu (volume (R.size j)))
      (fun j => 2*R.B j) ∧
    Converges (fun j => ((counts (R.size j)).r-1+mu (volume (R.size j))-
      2*rho (volume (R.size j))-R.S j)/R.S j) 0 := by
  have hr (j) := (mass_eq (R.size j) (R.sides j)).1
  have hg (j) := (mass_eq (R.size j) (R.sides j)).2.1
  have hx (j) := (mass_eq (R.size j) (R.sides j)).2.2
  have hv (j) := volume_eq (R.size j) (R.sides j)
  have he (j) (z : ℚ) := face_sum (R.size j) (R.sides j) z
  rw [show R.S = fun j => faceSum (area (compact (R.size j))) (1/3) from funext (fun j => he j (1/3))]
  have hm := R.filtered.corollary14_masses
  dsimp only [filtered] at hm
  simpa only [S,B,hr,hg,hx,hv,he] using hm

def tall (h : ∀ j, 3 ≤ (R.size j (R.axis j)).toNat) : TallRectangles where
  dim := R.filtered.dim
  size := R.filtered.size
  axis := R.filtered.axis
  sides := R.filtered.sides
  longest := R.filtered.longest
  long j := by
    change 3 ≤ (compact (R.size j) (active (R.size j) (R.nonunit_axis j))).toNat
    simpa only [compact,active_val] using h j
  growth := R.filtered.growth

theorem tall_conditional (h : ∀ j, 3 ≤ (R.size j (R.axis j)).toNat) :
    Equivalent (fun j => movableFraction (R.size j)) (fun j => R.S j/(2*R.B j)) ∧
    Converges (fun j => multipleFraction (R.size j)) 1 ∧
    Equivalent (fun j => invariantMovableFraction (R.size j)) (fun j => R.S j/(2*R.B j)) ∧
    Converges (fun j => invariantMultipleFraction (R.size j)) 1 := by
  let T := R.tall h
  have h₁ (j) := (fraction_eq (R.size j) (R.sides j)).1
  have h₂ (j) := (fraction_eq (R.size j) (R.sides j)).2.1
  have h₃ (j) := (fraction_eq (R.size j) (R.sides j)).2.2.1
  have h₄ (j) := (fraction_eq (R.size j) (R.sides j)).2.2.2
  have he (j) (z : ℚ) := face_sum (R.size j) (R.sides j) z
  have hT : (fun j => R.S j/(2*R.B j)) = fun j => T.S j/(2*T.B j) := by
    funext j
    simp only [S,B,he]
    rfl
  rw [hT]
  simpa only [h₁,h₂,h₃,h₄] using
    (show _ ∧ _ ∧ _ ∧ _ from
      ⟨T.dictionary_movable,T.dictionary_multiple,T.invariant_movable,T.invariant_multiple⟩)

end PaddedRectangles

private noncomputable def probabilities {d : ℕ} (n : Fin d → ℤ) : ℚ × ℚ × ℚ × ℚ :=
  (movableFraction n,multipleFraction n,invariantMovableFraction n,invariantMultipleFraction n)

private theorem constant_two {a b : ℕ} (h : a = b) :
    probabilities (fun _ : Fin a => (2:ℤ)) = probabilities (fun _ : Fin b => (2:ℤ)) := by
  subst b
  rfl

theorem cube_fraction_eq {d k : ℕ} (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i)
    (hd : dim n = k+1) (ht : ∀ i, 1 < n i → n i = 2) :
    movableFraction n = movableFraction (Cube.side k) ∧
    multipleFraction n = multipleFraction (Cube.side k) ∧
    invariantMovableFraction n = invariantMovableFraction (Cube.side k) ∧
    invariantMultipleFraction n = invariantMultipleFraction (Cube.side k) := by
  have he : compact n = fun _ => 2 := funext fun i => ht _ (active_side n i)
  have h : probabilities n = probabilities (compact n) := by
    simpa only [probabilities,Prod.mk.injEq] using fraction_eq n hn
  rw [he] at h
  have hh := h.trans (constant_two hd)
  simpa only [probabilities,Prod.mk.injEq] using hh

theorem padded_cube_conditional (d : ℕ → ℕ) (n : (j : ℕ) → Fin (d j) → ℤ)
    (hn : ∀ j i, 1 ≤ n j i) (hd : ∀ j, dim (n j) = j+1)
    (ht : ∀ j i, 1 < n j i → n j i = 2) :
    Equivalent (fun j => movableFraction (n j)) (fun j => (1/2:ℚ)^(Cube.width j+1)) ∧
    Equivalent (fun j => multipleFraction (n j)) (fun j => (j+1:ℚ)/2*(3/4:ℚ)^Cube.width j) ∧
    Equivalent (fun j => invariantMovableFraction (n j)) (fun j => rho (Cube.width j)/(2*(j+1:ℚ))) ∧
    Converges (fun j => invariantMultipleFraction (n j)) (1/2) := by
  have h₁ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).1
  have h₂ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.1
  have h₃ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.2.1
  have h₄ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.2.2
  simpa only [h₁,h₂,h₃,h₄] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨Cube.cube_dictionary_movable,Cube.cube_dictionary_multiple,
      Cube.cube_invariant_movable,Cube.cube_invariant_multiple⟩)

end Grid.UniformTransport
