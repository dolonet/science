import LocalLists

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}
  (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)

/-- A site assigned to a data index. -/
def IsData (x : X) : Prop := ∃ d : D, S.site (.inl d) = x

/-- At data sites, also require the second coordinate to be zero. -/
def requireData (x : X) (v w : F) : Prop := P x v w ∧ (IsData S x → w = 0)

variable [Fintype K] [CharP K 2] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]

theorem pass_root (n : ℕ) (U : Poly K n) :
    (∀ r ∈ T, U.val.eval r ∈ localLists S squareRoot P r) ↔
      (∀ x, P x (S.first n U x) (S.second n U x)) ∧ S.auxChecks n U = 0 := by
  rw [pass_local]
  exact and_congr_right fun _ => ⟨fun h => funext h, fun h y => congrFun h y⟩

theorem pass_root_data (n : ℕ) (U : Poly K n) :
    (∀ r ∈ T, U.val.eval r ∈ localLists S squareRoot (requireData S P) r) ↔
      (∀ x, P x (S.first n U x) (S.second n U x)) ∧
        S.auxChecks n U = 0 ∧ S.data n U = 0 := by
  rw [pass_root]
  constructor
  · rintro ⟨h, haux⟩
    refine ⟨fun x => (h x).1, haux, ?_⟩
    funext d
    rw [RowSystem.data_apply]
    exact (h (S.site (.inl d))).2 ⟨d, rfl⟩
  · rintro ⟨h, haux, hdata⟩
    refine ⟨fun x => ⟨h x, ?_⟩, haux⟩
    rintro ⟨d, rfl⟩
    exact congrFun hdata d

#print axioms Andreev.Two.pass_root
#print axioms Andreev.Two.pass_root_data

end Andreev.Two
