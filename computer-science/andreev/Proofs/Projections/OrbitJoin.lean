import ShiftOrbit

namespace Andreev.Direct

open scoped Classical

theorem closed_backward {V : Type} [Finite V] (f : Equiv.Perm V) (P : V → Prop)
    (closed : ∀ v, P v → P (f v)) : ∀ v, P (f v) → P v := by
  let step : Subtype P → Subtype P := fun v => ⟨f v, closed v v.property⟩
  have step_injective : Function.Injective step :=
    fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have step_surjective := Finite.surjective_of_injective step_injective
  intro v hv
  obtain ⟨u, hu⟩ := step_surjective ⟨f v, hv⟩
  have huv : (u : V) = v := f.injective (congrArg Subtype.val hu)
  exact huv ▸ u.property

theorem orbit_join {V : Type} [Fintype V] [DecidableEq V] (f : Equiv.Perm V) (a x y : V)
    (hx : Visits f a x) (hy : ¬ Visits f a y) :
    let g := (Equiv.swap x y).trans f
    (∀ z, Visits f a z → Visits g a z) ∧ Visits g a y := by
  let g := (Equiv.swap x y).trans f
  let O := Visits f a
  let T := Visits g a
  change (∀ z, O z → T z) ∧ T y
  have gx : g x = f y := by simp [g]
  have gy : g y = f x := by simp [g]
  have fixed (v : V) (hvx : v ≠ x) (hvy : v ≠ y) : g v = f v := by
    simp [g, Equiv.swap_apply_of_ne_of_ne hvx hvy]
  have nextO (v : V) : O v → O (f v) := visits_next
  have nextT (v : V) : T v → T (g v) := visits_next
  have prevO := closed_backward f O nextO
  have same : T x ↔ T y := by
    constructor
    · intro tx
      by_contra ty
      have closed (v : V) (hv : T v ∧ ¬ O v) : T (g v) ∧ ¬ O (g v) := by
        have hvx : v ≠ x := fun h => hv.2 (h.symm ▸ hx)
        have hvy : v ≠ y := fun h => ty (h ▸ hv.1)
        exact ⟨nextT v hv.1, fun h => hv.2 (prevO v (fixed v hvx hvy ▸ h))⟩
      have h : T (g x) ∧ ¬ O (g x) :=
        ⟨nextT x tx, fun h => hy (prevO y (gx ▸ h))⟩
      exact (closed_backward g (fun v => T v ∧ ¬ O v) closed x h).2 hx
    · intro ty
      by_contra tx
      have closed (v : V) (hv : T v ∧ O v) : T (g v) ∧ O (g v) := by
        have hvx : v ≠ x := fun h => tx (h ▸ hv.1)
        have hvy : v ≠ y := fun h => hy (h ▸ hv.2)
        exact ⟨nextT v hv.1, (fixed v hvx hvy).symm ▸ nextO v hv.2⟩
      have h : T (g y) ∧ O (g y) := ⟨nextT y ty, gy.symm ▸ nextO x hx⟩
      exact hy (closed_backward g (fun v => T v ∧ O v) closed y h).2
  have nextF (v : V) (hv : T v) : T (f v) := by
    by_cases hvx : v = x
    · subst v
      exact gy ▸ nextT y (same.mp hv)
    by_cases hvy : v = y
    · subst v
      exact gx ▸ nextT x (same.mpr hv)
    exact fixed v hvx hvy ▸ nextT v hv
  have included (v : V) (hv : O v) : T v := by
    obtain ⟨n, rfl⟩ := hv
    induction n with
    | zero => exact visits_self g a
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact nextF _ ih
  exact ⟨included, same.mp (included x hx)⟩

#print axioms Andreev.Direct.closed_backward
#print axioms Andreev.Direct.orbit_join

end Andreev.Direct
