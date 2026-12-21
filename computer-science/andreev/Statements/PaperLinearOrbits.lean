import WideComplete
import OrbitTime

namespace Andreev.Bit.PaperLinear

open Andreev.CubicFiber (tau tau_ne_zero tau_ne_a tau_tau_tau)

variable {K T : Type} [Field K]

/-- An admissible address lies in a three-point affine orbit. -/
def Regular (a x : K) : Prop :=
  x ≠ 0 ∧ x ≠ a ∧ tau a x ≠ x

theorem Regular.step {a x : K} (ha : a ≠ 0) (hx : Regular a x) :
    Regular a (tau a x) := by
  refine ⟨tau_ne_zero ha hx.2.1, tau_ne_a ha hx.1 hx.2.1, ?_⟩
  intro he
  have hh := congrArg (tau a) he
  rw [tau_tau_tau ha hx.1 hx.2.1, he] at hh
  exact hx.2.2 hh.symm

def SameOrbit (a x z : K) : Prop :=
  x = z ∨ x = tau a z ∨ x = tau a (tau a z)

/-- The smallest field rank on the three displayed points is an orbit identifier. -/
noncomputable def representative (e : Numbering K) (a x : K) : K :=
  e.elem ⟨min (e.rank x).val (min (e.rank (tau a x)).val (e.rank (tau a (tau a x))).val),
    (min_le_left _ _).trans_lt (e.rank x).isLt⟩

theorem representative_rank (e : Numbering K) (a x : K) :
    (e.rank (representative e a x)).val =
      min (e.rank x).val (min (e.rank (tau a x)).val (e.rank (tau a (tau a x))).val) := by
  simp [representative, Numbering.rank]

theorem representative_orbit (e : Numbering K) (a x : K) :
    SameOrbit a (representative e a x) x := by
  unfold SameOrbit
  have h := representative_rank e a x
  have identify (z : K) (hz : (e.rank (representative e a x)).val = (e.rank z).val) :
      representative e a x = z := e.elem.symm.injective (Fin.ext hz)
  by_cases hx : (e.rank x).val ≤ min (e.rank (tau a x)).val (e.rank (tau a (tau a x))).val
  · exact Or.inl (identify x (h.trans (min_eq_left hx)))
  have hy : min (e.rank x).val (min (e.rank (tau a x)).val (e.rank (tau a (tau a x))).val)
      = min (e.rank (tau a x)).val (e.rank (tau a (tau a x))).val :=
    min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hx))
  by_cases hz : (e.rank (tau a x)).val ≤ (e.rank (tau a (tau a x))).val
  · exact Or.inr (Or.inl (identify _ (h.trans (hy.trans (min_eq_left hz)))))
  · exact Or.inr (Or.inr (identify _ (h.trans (hy.trans
      (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hz)))))))

theorem representative_step (e : Numbering K) {a x : K} (ha : a ≠ 0)
    (hx : Regular a x) : representative e a (tau a x) = representative e a x := by
  apply e.elem.symm.injective
  apply Fin.ext
  change (e.rank (representative e a (tau a x))).val = (e.rank (representative e a x)).val
  simp only [representative_rank, tau_tau_tau ha hx.1 hx.2.1]
  ac_rfl

theorem SameOrbit.symm {a x z : K} (ha : a ≠ 0) (hz : Regular a z)
    (h : SameOrbit a x z) : SameOrbit a z x := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (tau_tau_tau ha hz.1 hz.2.1).symm)
  · exact Or.inr (Or.inl (tau_tau_tau ha hz.1 hz.2.1).symm)

theorem SameOrbit.trans {a x y z : K} (ha : a ≠ 0) (hz : Regular a z)
    (hxy : SameOrbit a x y) (hyz : SameOrbit a y z) : SameOrbit a x z := by
  rcases hyz with rfl | rfl | rfl
  · exact hxy
  · rcases hxy with rfl | rfl | hh
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hh.trans (tau_tau_tau ha hz.1 hz.2.1))
  · rcases hxy with rfl | hh | hh
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hh.trans (tau_tau_tau ha hz.1 hz.2.1))
    · exact Or.inr (Or.inl (hh.trans (congrArg (tau a) (tau_tau_tau ha hz.1 hz.2.1))))

theorem representative_eq_iff (e : Numbering K) {a x z : K} (ha : a ≠ 0)
    (hx : Regular a x) (hz : Regular a z) :
    representative e a x = representative e a z ↔ SameOrbit a x z := by
  constructor
  · intro he
    have hh := (representative_orbit e a x).symm ha hx
    rw [he] at hh
    exact hh.trans ha hz (representative_orbit e a z)
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact representative_step e ha hz
    · exact (representative_step e ha (hz.step ha)).trans (representative_step e ha hz)

abbrev OrbitIndex (e : Numbering K) (a : K) (y : T → K) :=
  Set.range (representative e a ∘ y)

noncomputable instance [Fintype K] (e : Numbering K) (a : K) (y : T → K) :
    Fintype (OrbitIndex e a y) := by
  classical
  exact Fintype.ofFinite _

/-- Only orbits met by the supplied rows appear in the index. -/
noncomputable def orbitRows [Fintype K] (e : Numbering K) (a : K) (y : T → K)
    (ha : a ≠ 0) (hy : ∀ t, Regular a (y t)) : OrbitRows (I := OrbitIndex e a y) y := by
  have good (j : OrbitIndex e a y) : Regular a j.val := by
    obtain ⟨t, ht⟩ := j.property
    rw [← ht]
    rcases representative_orbit e a (y t) with h | h | h
    · rw [show (representative e a ∘ y) t = y t from h]
      exact hy t
    · rw [show (representative e a ∘ y) t = tau a (y t) from h]
      exact (hy t).step ha
    · rw [show (representative e a ∘ y) t = tau a (tau a (y t)) from h]
      exact ((hy t).step ha).step ha
  have fixed (j : OrbitIndex e a y) : representative e a j.val = j.val := by
    obtain ⟨t, ht⟩ := j.property
    rw [← ht]
    exact (representative_eq_iff e ha (by rw [ht]; exact good j) (hy t)).mpr
      (representative_orbit e a (y t))
  exact ⟨a, ha, Subtype.val, fun j => (good j).1, fun j => (good j).2.1,
    fun j => (good j).2.2, fun j l h => Subtype.ext (by
      have hh := (representative_eq_iff e ha (good j) (good l)).mpr h
      rwa [fixed j, fixed l] at hh),
    fun t => ⟨representative e a (y t), ⟨t, rfl⟩⟩,
    fun t => (representative_orbit e a (y t)).symm ha (hy t)⟩

theorem orbitRows_eq_iff [Fintype K] (e : Numbering K) (a : K) (y : T → K)
    (ha : a ≠ 0) (hy : ∀ t, Regular a (y t)) (s t : T) :
    (orbitRows e a y ha hy).i s = (orbitRows e a y ha hy).i t ↔ SameOrbit a (y s) (y t) := by
  constructor
  · intro h
    exact (representative_eq_iff e ha (hy s) (hy t)).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((representative_eq_iff e ha (hy s) (hy t)).mpr h)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {e : ∀ i, Numbering (F i)} {a z : ∀ i, F i}

theorem representative_time (field : FieldTime x e) (act : ValueTime x e a)
    (point : ValueTime x e z) : ValueTime x e (fun i => representative (e i) (a i) (z i)) := by
  have step {b : ∀ i, F i} (v : ValueTime x e b) : ValueTime x e (fun i => tau (a i) (b i)) :=
    field.div (field.pow act (WordTime.fixed x (marks 2))) (field.sub act v)
  have first := step point
  have second := step first
  exact (point.min (first.min second)).congr (fun _ => rfl)
    (fun i => congrArg marks (representative_rank (e i) (a i) (z i)).symm)

#print axioms orbitRows_eq_iff
#print axioms representative_time

end Andreev.Bit.PaperLinear
