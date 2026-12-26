import Grid.FixedGreedyPack

/-! A generated candidate is exactly a single serialized record. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

def chooseSlots (s : Seed) : Slot n₀ → Bool
  | .inl i => s.1.1.testBit i.val
  | .inr (.inl i) => s.1.2.testBit i.val
  | .inr (.inr (i,j)) => placed Z s i.val j.val

theorem raw_cells : FixedCheck.cells Z = List.range (volume b.h) := by
  change bounded b.rows (volumeOf (load b [])) = _
  rw [volume_eq]
  exact bounded_eq _ _ (cell_input_bound b)

theorem record_pack (s : Seed) :
    record Z s = pack (chooseSlots b s) := by
  rw [record,raw_cells,pack_eq,← List.map_coe_finRange]
  simp only [List.bind,List.map_map,List.ofFn_eq_map]
  rfl

variable (w : Slot (volume b.h) → Bool)
def singleEvidence (b : Box) (w : Slot (volume b.h) → Bool) : Evidence (volume b.h) (2^volume b.h) :=
  ⟨1,Nat.two_pow_pos _,printEvidence (fun _ : Fin 1 => w),printEvidence_length _⟩

noncomputable def interpret : Record (screen b.h) := w ∘ (layout b.sides_positive).slot.symm
noncomputable def decode := Certificate.decode (screen b.h) (readCode (interpret b w))

theorem single_bits : (singleEvidence b w).bits = pack w := single _
theorem single_table :
    FixedCheck.table b (singleEvidence b w) =
      (R).entries b.budget.get (meaning b.sides_positive b.rowBit)
        ((R).pack (fun _ : Fin 1 => interpret b w)) := by
  rw [FixedCheck.table,indexed_eq]
  have hw : (singleEvidence b w).get = fun _ : Fin 1 => w :=
    printed_get (Nat.two_pow_pos _) _
  rw [hw]
  congr 1
  funext i j
  simp [interpret,Layout.pack]

theorem valid_eq (full : Bool) :
    valid Z full (pack w) = true ↔
      Coherent (interpret b w) ∧ Certificate.Check Ω full (readCode (interpret b w)) := by
  rw [valid,← single_bits]
  change rule (view b (singleEvidence b w)) full (0 : Fin 1).val = true ↔ _
  rw [rule_eq b (singleEvidence b w) full (0 : Fin 1),single_table]
  exact (R).ok_spec _ _ _ _ _

theorem hit_eqv (r : Fin (2^volume b.h)) :
    FixedCheck.hit (insert Z (pack w)) 0 r.val = true ↔ ((R).row r).val ∈ decode b w := by
  rw [← single_bits]
  change FixedCheck.hit (view b (singleEvidence b w)) (0 : Fin 1).val r.val = true ↔ _
  rw [FixedCheck.hit_eq b (singleEvidence b w) (0 : Fin 1) r,single_table]
  exact (R).hit_spec _ _ _ _ _

end Grid.FixedGreedy
