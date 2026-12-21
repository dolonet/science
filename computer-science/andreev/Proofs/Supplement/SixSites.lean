import SixWords
import SixExpand

namespace Andreev.SixCheck

def bar (t : ℕ) : ℕ := t ^^^ (t / 1024)

def sixRepresentatives (h n : ℕ) : List ℕ :=
  (((List.range n).map (fun a => pair a h)).filter (fun t => decide (t < bar t))).take 6

def sixA : List ℕ := List.range 30

def sixB : List ℕ :=
  (List.range' 30 6) ++
    ((sixRepresentatives 1 16 ++ sixRepresentatives 2 16).bind (fun t => [t, bar t]))

def sixT : List ℕ := sixA ++ sixB

def auxSite (i : ℕ) : ℕ :=
  if i < 33 then i + 3
  else if i < 45 then i - 33 + 1024
  else i - 45 + 2048

def externalSite (j : ℕ) : ℕ := (31337 * j + 27183) % 1048576

theorem sixRepresentatives_one :
    sixRepresentatives 1 16 = [1024, 1026, 1028, 1030, 1032, 1034] := by decide

theorem sixRepresentatives_two :
    sixRepresentatives 2 16 = [2048, 2049, 2052, 2053, 2056, 2057] := by decide

theorem sixRepresentatives_prefix (h : ℕ) (hh : h = 1 ∨ h = 2) :
    sixRepresentatives h 16 = sixRepresentatives h 1024 := by
  have split : List.range 16 ++ List.range' 16 1008 = List.range 1024 := by
    rw [List.range_eq_range' 16, List.range_eq_range' 1024]
    exact List.range'_append 0 16 1008 1
  unfold sixRepresentatives
  rw [← split, List.map_append, List.filter_append, List.take_append_of_le_length]
  rcases hh with rfl | rfl <;> decide

theorem sixA_length : sixA.length = 30 := by decide

theorem sixB_length : sixB.length = 30 := by decide

theorem sixT_length : sixT.length = 60 := by decide

theorem sixT_nodup : sixT.Nodup := by decide

theorem sixT_lt {t : ℕ} (ht : t ∈ sixT) : t < 1048576 := by
  have bounds : sixT.all (fun a => decide (a < 1048576)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp bounds t ht)

theorem auxSite_strictMono : StrictMono (fun i : Fin 57 => auxSite i.val) := by
  intro i j hij
  change i.val < j.val at hij
  change auxSite i.val < auxSite j.val
  unfold auxSite
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem auxSite_injective : Function.Injective (fun i : Fin 57 => auxSite i.val) :=
  auxSite_strictMono.injective

theorem auxSite_order :
    List.ofFn (fun i : Fin 57 => auxSite i.val) =
      List.mergeSort (· ≤ ·) (sixT.filter (fun t => decide (2 < t))) := by decide

theorem auxSite_range {t : ℕ} :
    (∃ i : Fin 57, auxSite i.val = t) ↔ t ∈ sixT ∧ 2 < t := by
  calc
    (∃ i : Fin 57, auxSite i.val = t) ↔
        t ∈ List.ofFn (fun i : Fin 57 => auxSite i.val) := (List.mem_ofFn _ _).symm
    _ ↔ t ∈ sixT.filter (fun t => decide (2 < t)) := by
      rw [auxSite_order]
      exact (List.perm_mergeSort _ _).mem_iff
    _ ↔ t ∈ sixT ∧ 2 < t := by simp only [List.mem_filter, decide_eq_true_eq]

theorem auxSite_mem_sixT (i : Fin 57) : auxSite i.val ∈ sixT :=
  (auxSite_range.mp ⟨i, rfl⟩).1

theorem externalSite_lt (j : ℕ) : externalSite j < 1048576 :=
  Nat.mod_lt _ (by decide)

private def externalIndex (t : ℕ) : ℕ := (832985 * (t + 1021393)) % 1048576

private theorem externalIndex_site (j : ℕ) : externalIndex (externalSite j) = j % 1048576 := by
  unfold externalIndex externalSite
  rw [← Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]
  have inverse : 832985 * (31337 * j + 27183 + 1021393) =
      j + 1048576 * (24894 * j + 832985) := by omega
  rw [inverse, Nat.add_mul_mod_self_left]

theorem externalSite_injective : Function.Injective (fun j : Fin 1181 => externalSite j.val) := by
  intro j k h
  have he := congrArg externalIndex h
  rw [externalIndex_site, externalIndex_site, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at he
  · exact Fin.ext he
  · have := k.isLt
    omega
  · have := j.isLt
    omega

theorem externalSite_notMem_sixT {j : ℕ} (hj : j ≤ 1180) : externalSite j ∉ sixT := by
  intro h
  have outside : sixT.all (fun t => decide (1180 < externalIndex t)) = true := by decide
  have high := of_decide_eq_true (List.all_eq_true.mp outside (externalSite j) h)
  rw [externalIndex_site, Nat.mod_eq_of_lt (by omega)] at high
  omega

theorem externalSite_skipped : externalSite 1179 = 273346 := by decide

end Andreev.SixCheck

#print axioms Andreev.SixCheck.sixRepresentatives_prefix
#print axioms Andreev.SixCheck.sixA_length
#print axioms Andreev.SixCheck.sixB_length
#print axioms Andreev.SixCheck.sixT_length
#print axioms Andreev.SixCheck.sixT_nodup
#print axioms Andreev.SixCheck.sixT_lt
#print axioms Andreev.SixCheck.auxSite_order
#print axioms Andreev.SixCheck.auxSite_range
#print axioms Andreev.SixCheck.auxSite_mem_sixT
#print axioms Andreev.SixCheck.auxSite_injective
#print axioms Andreev.SixCheck.externalSite_notMem_sixT
#print axioms Andreev.SixCheck.externalSite_injective
#print axioms Andreev.SixCheck.externalSite_skipped
