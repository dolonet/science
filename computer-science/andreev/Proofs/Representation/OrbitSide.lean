import OrbitSets
import CubicSides

namespace Andreev.Routing

open Andreev.Word (turn)
open Andreev.CubicFiber (SideData tau tau_ne_a)

private theorem some_mem_orb_iff {K : Type} [Field K] [DecidableEq K] {a x z : K}
    (ha : a ≠ 0) (hx₀ : x ≠ 0) (hxa : x ≠ a) :
    some z ∈ orb a (some x) ↔ z = x ∨ z = tau a x ∨ z = tau a (tau a x) := by
  simp only [orb, turn, if_neg hxa, if_neg (tau_ne_a ha hx₀ hxa), Finset.mem_insert,
    Finset.mem_singleton, Option.some.injEq]

/-- Build side data from a prescribed representative in each orbit. -/
theorem explicit_orbit_side {K : Type} [Field K] [Fintype K] [DecidableEq K] {a : K}
    (ha : a ≠ 0) (F : Finset (Option K)) (y : ↥F → K)
    (hy : ∀ i : ↥F, i.val = some (y i))
    (hg : ∀ i, y i ≠ 0 ∧ y i ≠ a ∧ tau a (y i) ≠ y i)
    (hne : 0 < F.card)
    (hsmall : (100 : ℝ) * ((3 * F.card : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (r : ↥(F.image (orb a)) → ↥F)
    (hr : ∀ b, orb a (r b).val = b.val) :
    ∃ d : SideData (I := ↥(F.image (orb a))) y,
      d.i = (fun i : ↥F => ⟨orb a i.val, Finset.mem_image_of_mem _ i.property⟩) ∧
      d.a = a ∧ d.x = y ∘ r ∧ d.c = F.card ∧ d.d = 3 * F.card := by
  let I := ↥(F.image (orb a))
  let i (t : ↥F) : I := ⟨orb a t.val, Finset.mem_image_of_mem _ t.property⟩
  refine ⟨{
    a := a
    a_ne_zero := ha
    x := y ∘ r
    x_ne_zero := fun k => (hg (r k)).1
    x_ne_pole := fun k => (hg (r k)).2.1
    moved := fun k => (hg (r k)).2.2
    distinct_orbits := ?_
    i := i
    row_orbit := ?_
    c := F.card
    d := 3 * F.card
    degree_eq := rfl
    c_pos := hne
    degree_le := ?_
    degree_small := hsmall
  }, rfl, rfl, rfl, rfl, rfl⟩
  · intro k l h
    apply Subtype.ext
    rw [← hr k, ← hr l, hy (r k), hy (r l)]
    exact (orb_eq ha _ _).mpr
      ((some_mem_orb_iff ha (hg (r l)).1 (hg (r l)).2.1).mpr h)
  · intro t
    have ht : orb a t.val = orb a (r (i t)).val := (hr (i t)).symm
    rw [hy t, hy (r (i t))] at ht
    exact (some_mem_orb_iff ha (hg (r (i t))).1 (hg (r (i t))).2.1).mp
      ((orb_eq ha _ _).mp ht)
  · change 2 * Fintype.card I ≤ 3 * F.card
    have hcard : Fintype.card I ≤ F.card := by
      simpa only [I, Fintype.card_coe] using (Finset.card_image_le (s := F) (f := orb a))
    omega

/-- Use one representative from each orbit meeting the finite set of rows. -/
theorem orbit_side {K : Type} [Field K] [Fintype K] [DecidableEq K] {a : K}
    (ha : a ≠ 0) (F : Finset (Option K)) (y : ↥F → K)
    (hy : ∀ i : ↥F, i.val = some (y i))
    (hg : ∀ i, y i ≠ 0 ∧ y i ≠ a ∧ tau a (y i) ≠ y i)
    (hne : 0 < F.card)
    (hsmall : (100 : ℝ) * (↑(3 * F.card : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K)) :
    ∃ d : SideData (I := ↥(F.image (orb a))) y,
      d.i = (fun i : ↥F => ⟨orb a i.val, Finset.mem_image_of_mem _ i.property⟩) := by
  let I := ↥(F.image (orb a))
  have hex (k : I) : ∃ t : ↥F, orb a t.val = k.val := by
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp k.property
    exact ⟨⟨z, hz⟩, heq⟩
  choose r hr using hex
  obtain ⟨d, hi, _⟩ := explicit_orbit_side ha F y hy hg hne hsmall r hr
  exact ⟨d, hi⟩

#print axioms explicit_orbit_side
#print axioms orbit_side

end Andreev.Routing
