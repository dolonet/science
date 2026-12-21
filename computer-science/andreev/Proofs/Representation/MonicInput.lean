import ResidueTime
import UniformReadout

namespace Andreev.Bit

open DG285.Membership

universe u

/-- The coefficient array below the leading term, in order of increasing degree. -/
def lowerArray {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) :
    Fin f.natDegree → Fin p := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact fun i => ⟨(f.coeff i.val).val, (f.coeff i.val).val_lt⟩

/-- Read lower coefficients from the array and reconstruct the implicit
leading coefficient and all coefficients above it. -/
theorem PolyCost.ofMonic {I : Type u} {A : Type} [Fintype A]
    {x : I → List A} {p : I → ℕ} [∀ t, Fact (p t).Prime]
    {f : ∀ t, Polynomial (ZMod (p t))} (hm : ∀ t, (f t).Monic)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (lower : WordTime x (fun t => numericTable (lowerArray (f t)))) :
    PolyCost x f := by
  intro J B _ y r j source idx
  have deg := source.trans (degree.reindex r)
  refine (idx.lt deg).cases ?_ ?_
  · let yes : {s : J // decide (j s < (f (r s)).natDegree) = true} → J :=
      Subtype.val
    let i (s : {s : J // decide (j s < (f (r s)).natDegree) = true}) :
        Fin (f (r (yes s))).natDegree := ⟨j (yes s), of_decide_eq_true s.property⟩
    exact WordTime.arrayEntry (fun s => lowerArray (f (r (yes s)))) i
      ((source.trans (lower.reindex r)).reindex yes)
      ((source.trans (base.reindex r)).reindex yes) (idx.reindex yes)
  · let no : {s : J // decide (j s < (f (r s)).natDegree) = false} → J :=
      Subtype.val
    refine ((idx.reindex no).le (deg.reindex no) |>.cond
      (WordTime.fixed _ (marks 1)) (WordTime.fixed _ (marks 0))).congr (fun _ => rfl) ?_
    intro s
    have hge : (f (r (no s))).natDegree ≤ j (no s) :=
      Nat.le_of_not_gt (of_decide_eq_false s.property)
    by_cases h : j (no s) ≤ (f (r (no s))).natDegree
    · have heq := Nat.le_antisymm h hge
      haveI : Fact (1 < p (r (no s))) :=
        ⟨(Fact.out : (p (r (no s))).Prime).one_lt⟩
      rw [if_pos (decide_eq_true h), heq, (hm _).coeff_natDegree, ZMod.val_one]
    · rw [if_neg (by simp [h]), Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h),
        ZMod.val_zero]

/-- The zero residue is represented by the all-zero digit vector. -/
theorem index_zero {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (hm : f.Monic) :
    ((FieldInput.index f hm).symm 0).val = 0 := by
  let a : Fin (FieldInput.Q f) := ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩
  have hrep : FieldInput.representative (FieldInput.digits p f.natDegree a) = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    apply (ZMod.val_eq_zero _).mp
    rw [coefficient_value]
    simp [a]
  have hindex : FieldInput.index f hm a = 0 := by
    rw [FieldInput.index_eq_mk, hrep, map_zero]
  rw [← hindex, Equiv.symm_apply_apply]

#print axioms lowerArray
#print axioms PolyCost.ofMonic
#print axioms index_zero

end Andreev.Bit
