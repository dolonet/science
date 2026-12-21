import CostCatalogue
import ScalarBits

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Bit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {s b k B : ℕ} (t : Catalogue K k s b B)

def positions : Finset K := Finset.univ.map t.switch

theorem mem_positions (z : K) : z ∈ t.positions ↔ ∃ j, t.switch j = z := by
  simp [positions]

theorem positions_card : t.positions.card = b := by simp [positions]

noncomputable def slot : Fin b ≃ t.positions :=
  Equiv.ofBijective (fun j => ⟨t.switch j,(t.mem_positions _).mpr ⟨j,rfl⟩⟩)
    ⟨fun _ _ h => t.switch.injective (congrArg Subtype.val h), by
      intro z
      obtain ⟨j,hj⟩ := (t.mem_positions z.val).mp z.property
      exact ⟨j,Subtype.ext hj⟩⟩

theorem slot_value (z : t.positions) : t.switch (t.slot.symm z) = z.val :=
  congrArg Subtype.val (t.slot.apply_symm_apply z)

def offSetting : Input b := fun _ => false

noncomputable def asTable : Table t.positions s where
  label z y := scalarBit (decide (y ∈ t.lists (t.slot.symm z) true))
  switchAvailable z := t.lists (t.slot.symm z) false ∪ t.lists (t.slot.symm z) true
  fixedAllowed z := {y | (t.read offSetting).matrix z y = true}
  dataAddress := (t.read offSetting).address
  dataOutsideSwitch i h := by
    obtain ⟨j,hj⟩ := (t.mem_positions _).mp h
    exact t.separate offSetting i j hj.symm
  dataList := (t.read offSetting).symbols
  disjointData := (t.read offSetting).disjoint

theorem list_iff (z : t.positions) (a : Bool) (y : K) :
    y ∈ t.asTable.switchAvailable z ∧ t.asTable.label z y = scalarBit a ↔
      y ∈ t.lists (t.slot.symm z) a := by
  change y ∈ t.lists _ false ∪ t.lists _ true ∧
    scalarBit (decide (y ∈ t.lists _ true)) = scalarBit a ↔ _
  rw [Finset.mem_union, EmbeddingLike.apply_eq_iff_eq]
  cases a
  · simp only [decide_eq_false_iff_not]
    exact ⟨fun h => h.1.resolve_right h.2, fun h =>
      ⟨Or.inl h,Finset.disjoint_left.mp (t.disjoint _) h⟩⟩
  · simp only [decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨Or.inr h,h⟩⟩

theorem list_width {H : ℕ} (hw : t.SwitchWidth H) (z : t.positions) (a : ZMod 2) :
    ((t.asTable.switchAvailable z).filter (fun y => t.asTable.label z y = a)).card ≤ H := by
  obtain ⟨v,rfl⟩ := scalarBit.surjective a
  have h : (t.asTable.switchAvailable z).filter (fun y => t.asTable.label z y = scalarBit v) =
      t.lists (t.slot.symm z) v := by
    ext y
    rw [Finset.mem_filter, t.list_iff]
  rw [h]
  exact hw _ _

#print axioms positions_card
#print axioms slot_value
#print axioms list_iff
#print axioms list_width

end Andreev.Cost.Catalogue
