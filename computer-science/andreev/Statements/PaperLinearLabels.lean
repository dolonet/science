import PaperLinearInput

namespace Andreev.Bit.PaperLinear

open Andreev.Trace

variable {F T L R Y : Type} [Field F] [AddCommGroup Y] [Module F Y]

theorem signed_labels_iff (l : T → L) (r : T → R) (v : T → Y) :
    v ∈ labels F Y l r ↔ ∃ (left : L → Y) (right : R → Y),
      ∀ t, v t = right (r t) - left (l t) := by
  unfold labels
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨left, rfl⟩, _, ⟨right, rfl⟩, rfl⟩
    exact ⟨-left, right, fun t => by
      change left (l t) + right (r t) = right (r t) - -left (l t)
      simp [add_comm]⟩
  · rintro ⟨left, right, hv⟩
    refine ⟨_, LinearMap.mem_range_self _ (-left), _, LinearMap.mem_range_self _ right, ?_⟩
    funext t
    change -left (l t) + right (r t) = v t
    rw [hv, sub_eq_add_neg, add_comm]

section Coordinates

variable (F) {u : ℕ} (l : T → L) (r : T → R)

theorem labels_coordinates (v : T → Fin u → F) :
    v ∈ labels F (Fin u → F) l r ↔ ∀ j, (fun t => v t j) ∈ labels F F l r := by
  constructor
  · intro hv j
    obtain ⟨a, b, eq⟩ := (signed_labels_iff (F := F) l r v).mp hv
    exact (signed_labels_iff (F := F) l r _).mpr
      ⟨fun s => a s j, fun s => b s j, fun t => congrFun (eq t) j⟩
  · intro hv
    classical
    choose a b eq using fun j => (signed_labels_iff (F := F) l r (fun t => v t j)).mp (hv j)
    exact (signed_labels_iff (F := F) l r _).mpr
      ⟨fun s j => a j s, fun s j => b j s, fun t => funext (fun j => eq j t)⟩

/-- Transposition identifies the vector label space with one scalar label space per coordinate. -/
def labelsEquiv : ↥(labels F (Fin u → F) l r) ≃ₗ[F] (Fin u → ↥(labels F F l r)) where
  toFun v j := ⟨fun t => v.val t j, (labels_coordinates F l r v.val).mp v.property j⟩
  invFun v := ⟨fun t j => (v j).val t,
    (labels_coordinates F l r _).mpr (fun j => (v j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem labels_rank [Fintype T] :
    FiniteDimensional.finrank F (labels F (Fin u → F) l r) =
      u * FiniteDimensional.finrank F (labels F F l r) := by
  rw [(labelsEquiv F l r).finrank_eq, FiniteDimensional.finrank_pi_fintype]
  simp

end Coordinates

namespace Input

variable (i : Input)

noncomputable def scalarSpace : Submodule (ZMod i.p) (Fin i.m → ZMod i.p) :=
  labels (ZMod i.p) (ZMod i.p) i.leftRows.i i.rightRows.i

theorem degree_eq : i.degree =
    3 * (i.u * FiniteDimensional.finrank (ZMod i.p) i.scalarSpace) + i.m := by
  unfold degree space scalarSpace
  rw [labels_rank]

theorem mem_space (v : Fin i.m → Fin i.u → ZMod i.p) :
    v ∈ i.space ↔ ∃ (l r : Fin i.m → Fin i.u → ZMod i.p),
      (∀ s t, SameOrbit i.left (i.address s) (i.address t) → l s = l t) ∧
      (∀ s t, SameOrbit i.right (i.address s) (i.address t) → r s = r t) ∧
      (∀ t, v t = r t - l t) := by
  constructor
  · intro hv
    obtain ⟨l, r, eq⟩ := (signed_labels_iff (F := ZMod i.p) i.leftRows.i i.rightRows.i v).mp hv
    refine ⟨l ∘ i.leftRows.i, r ∘ i.rightRows.i, ?_, ?_, eq⟩
    · exact fun s t h => congrArg l ((orbitRows_eq_iff _ _ _ _ _ s t).mpr h)
    · exact fun s t h => congrArg r ((orbitRows_eq_iff _ _ _ _ _ s t).mpr h)
  · rintro ⟨l,r,hl,hr,eq⟩
    have surj (a : i.K) (ha : a ≠ 0) (hy : ∀ t, Regular a (i.address t)) :
        Function.Surjective (orbitRows i.number a i.address ha hy).i := by
      intro j
      obtain ⟨t, ht⟩ := j.property
      exact ⟨t, Subtype.ext ht⟩
    have sl : Function.Surjective i.leftRows.i := surj _ _ _
    have sr : Function.Surjective i.rightRows.i := surj _ _ _
    refine (signed_labels_iff (F := ZMod i.p) i.leftRows.i i.rightRows.i v).mpr
      ⟨l ∘ Function.surjInv sl, r ∘ Function.surjInv sr, ?_⟩
    intro t
    have left := (orbitRows_eq_iff i.number i.left i.address i.left_ne_zero
      i.left_regular (Function.surjInv sl (i.leftRows.i t)) t).mp
      (Function.rightInverse_surjInv sl (i.leftRows.i t))
    have right := (orbitRows_eq_iff i.number i.right i.address i.right_ne_zero
      i.right_regular (Function.surjInv sr (i.rightRows.i t)) t).mp
      (Function.rightInverse_surjInv sr (i.rightRows.i t))
    simpa only [Function.comp_apply, hl _ _ left, hr _ _ right] using eq t

end Input

#print axioms Input.degree_eq
#print axioms Input.mem_space

end Andreev.Bit.PaperLinear
