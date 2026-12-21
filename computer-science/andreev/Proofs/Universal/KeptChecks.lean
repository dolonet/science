import ControlData

namespace Andreev.Two

open DG29.TraceControls FiniteDimensional

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)

def checkAddress : c.checks ↪ K where
  toFun j := j.val.val
  inj' _ _ h := Subtype.ext (Subtype.ext h)

def switchAddress : c.switches ↪ K :=
  (Function.Embedding.subtype _).trans c.checkAddress

noncomputable def kept : Finset K := by
  classical
  exact T ∪ Finset.univ.map c.checkAddress

theorem mem_kept (r : K) :
    r ∈ c.kept ↔ r ∈ T ∨ ∃ j : c.checks, j.val.val = r := by
  classical
  simp only [kept, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem kept_size : c.kept.card = 2 * l + (4 * l - Fintype.card D) * m := by
  classical
  have hd : Disjoint T (Finset.univ.map c.checkAddress) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr he
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    exact j.val.property hr
  rw [kept, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_univ,
    ← Nat.card_eq_fintype_card, c.total, c.size]

theorem switch_kept (j : c.switches) : c.switchAddress j ∈ c.kept :=
  (c.mem_kept _).mpr (.inr ⟨j.val,rfl⟩)

theorem switch_outside (j : c.switches) : c.switchAddress j ∉ T :=
  j.val.val.property

end ControlData

#print axioms ControlData.mem_kept
#print axioms ControlData.kept_size
#print axioms ControlData.switch_kept
#print axioms ControlData.switch_outside

end Andreev.Two
