import FreshOrbit

namespace Andreev.Subfield

open Function Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

noncomputable def Extension.key (z : K) : {s : Finset K // s.card ≤ r} := by
  classical
  exact ⟨univ.image (fun i : Fin r => q.σ^[i.val] z),
    card_image_le.trans (by simp)⟩

private theorem mem_key (x z : K) :
    x ∈ (q.key z).val ↔ ∃ i : Fin r, q.σ^[i.val] z = x := by
  classical
  simp [Extension.key]

private theorem self_mem_key (x : K) : x ∈ (q.key x).val :=
  (mem_key q x x).mpr ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_two q.length⟩, rfl⟩

theorem Extension.key_eq (z w : K) :
    q.key z = q.key w ↔ ∃ i : Fin r, z = q.σ^[i.val] w := by
  have zero : 0 < r := lt_of_lt_of_le Nat.zero_lt_two q.length
  let i₀ : Fin r := ⟨0, zero⟩
  have subset_of_iter {x y : K} (i : Fin r) (eq : x = q.σ^[i.val] y) :
      (q.key x).val ⊆ (q.key y).val := by
    intro a ha
    obtain ⟨j, rfl⟩ := (mem_key q a x).mp ha
    refine (mem_key q _ y).mpr ⟨⟨(j.val + i.val) % r, Nat.mod_lt _ zero⟩, ?_⟩
    rw [(show IsPeriodicPt q.σ r y from q.cycle y).iterate_mod_apply,
      iterate_add_apply, eq]
  constructor
  · intro eq
    obtain ⟨i, hi⟩ := (mem_key q z w).mp (eq ▸ self_mem_key q z)
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := orbit_intersection q.σ (q.cycle w) (q.cycle z) i i₀ hi.symm
    exact Subtype.ext (Subset.antisymm (subset_of_iter i hi) (subset_of_iter j hj))

theorem Extension.exclude {m : ℕ} (S : Finset {s : Finset K // s.card ≤ r})
    (h : S.card < m) :
    ∃ used : Finset K, used.card ≤ r*m-r ∧ ∀ z : K, z ∉ used → q.key z ∉ S := by
  classical
  refine ⟨S.biUnion Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ ∑ s in S, s.val.card := card_biUnion_le
      _ ≤ ∑ _s in S, r := sum_le_sum (fun s _ => s.property)
      _ = S.card * r := by simp
      _ ≤ r * (m - 1) := by
        rw [mul_comm S.card r]
        exact Nat.mul_le_mul_left r (by omega)
      _ = r*m-r := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro z hz hkey
    exact hz (mem_biUnion.mpr ⟨q.key z, hkey, self_mem_key q z⟩)

#print axioms Andreev.Subfield.Extension.key
#print axioms Andreev.Subfield.Extension.key_eq
#print axioms Andreev.Subfield.Extension.exclude

end Andreev.Subfield
