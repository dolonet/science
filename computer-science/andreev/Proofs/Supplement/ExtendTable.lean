import RaisePolys
import ExtendLabels
import TruthTime

namespace Andreev.Raise

open Andreev.Network Andreev.Bit Andreev.Projection

/-- Extending an arbitrary readable table preserves every label cardinality. -/
theorem lift_table {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    (e : F →+* K) {n k D : ℕ} {a : (Fin n → Bool) → Prop} (t : ReadableTable F k a)
    (hk : k < Fintype.card F) (le : k ≤ D) (room : Fintype.card F - k ≤ Fintype.card K - D) :
    ∃ T : ReadableTable K D a, (∀ i, T.address i = e (t.address i)) ∧
      ∀ i b, (T.symbols i b).card = (t.symbols i b).card := by
  classical
  let S (x : F) := {y | t.matrix x y = true}
  obtain ⟨Z,b,nz,_,ev⟩ := raise_polys e hk le room S
  obtain ⟨L,card,disjoint,mem⟩ := labels e t Z nz
  let U := paddedRow (kept e) Z (source e S)
  let M (x y : K) := truthBit (y ∈ U x)
  let addr := t.address.trans (⟨e,e.injective⟩ : F ↪ K)
  have part (i : Fin n) (y : K) : M (addr i) y = true ↔ y ∈ L i false ∨ y ∈ L i true := by
    change truthBit (y ∈ paddedRow (kept e) Z (source e S) (e (t.address i))) = true ↔ _
    rw [truthBit_iff,paddedRow,if_pos (mem_kept e _),mem,mem]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (mem_source e S _ _).mp hz
      exact ((t.partition i w).mp hw).imp (fun h => ⟨w,h,rfl⟩) (fun h => ⟨w,h,rfl⟩)
    · rintro (⟨w,h,rfl⟩|⟨w,h,rfl⟩)
      · exact ⟨e w,(mem_source e S _ _).mpr ⟨w,(t.partition i w).mpr (Or.inl h),rfl⟩,rfl⟩
      · exact ⟨e w,(mem_source e S _ _).mpr ⟨w,(t.partition i w).mpr (Or.inr h),rfl⟩,rfl⟩
  let convert : {P : BoundedPolynomial K D // ∀ x, M x (P.val.eval x) = true} ≃ Fits K D U :=
    Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => truthBit_iff _))
  let corr := convert.trans (b.symm.trans t.equiv)
  refine ⟨⟨M,addr,L,part,disjoint,corr,?_⟩,fun _ => rfl,card⟩
  intro P i
  let f := b.symm (convert P)
  have h : (b f).val.val = P.val.val :=
    congrArg (fun Q => Q.val.val) (b.apply_symm_apply (convert P))
  rw [mem]
  exact ⟨_, t.reads f i, (ev f (t.address i)).symm.trans
    (congrArg (fun Q => Q.eval (e (t.address i))) h)⟩

#print axioms lift_table

end Andreev.Raise
