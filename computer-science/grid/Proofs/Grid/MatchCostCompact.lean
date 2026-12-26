import Grid.MatchCostInput

/-! Compact sparse binary variable addresses by sorted insertion. The
list has at most three entries per clause before removing repetitions. -/
namespace Grid.MatchCost
open Finset ThreeMatching
open Complexity.ThreeSAT

def compact {α : Type} [LinearOrder α] : List α → List α × ℕ
  | [] => ([],1)
  | a :: xs =>
    let r := compact xs
    (if a ∈ r.1 then r.1 else List.orderedInsert (· ≤ ·) a r.1,
      r.2+2*r.1.length+4)

theorem compact_length {α : Type} [LinearOrder α] (xs : List α) :
    (compact xs).1.length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    dsimp only [compact]
    split
    · exact ih.trans (Nat.le_succ _)
    · rw [(List.perm_orderedInsert (· ≤ ·) a (compact xs).1).length_eq]
      exact Nat.succ_le_succ ih

theorem compact_work {α : Type} [LinearOrder α] (xs : List α) :
    (compact xs).2 ≤ 4*(xs.length+1)^2 := by
  induction xs with
  | nil => norm_num [compact]
  | cons a xs ih =>
    have h := compact_length xs
    simp only [compact,List.length_cons]
    nlinarith

theorem compact_mem {α : Type} [LinearOrder α] {a : α} (xs : List α) :
    a ∈ (compact xs).1 ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Iff.rfl
  | cons b xs ih =>
    dsimp only [compact]
    by_cases h : b ∈ (compact xs).1
    · have h' : b ∈ xs := (ih (a:=b)).mp h
      rw [if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr,fun ha => ha.elim (fun h => h ▸ h') id⟩
    · rw [if_neg h,(List.perm_orderedInsert (· ≤ ·) b (compact xs).1).mem_iff,
        List.mem_cons,List.mem_cons,ih]

theorem compact_nodup {α : Type} [LinearOrder α] (xs : List α) :
    (compact xs).1.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    dsimp only [compact]
    split
    · exact ih
    · exact (List.perm_orderedInsert (· ≤ ·) a (compact xs).1).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨by assumption,ih⟩)

theorem compact_sorted {α : Type} [LinearOrder α] (xs : List α) :
    List.Sorted (· ≤ ·) (compact xs).1 := by
  induction xs with
  | nil => simp [compact]
  | cons a xs ih =>
    dsimp only [compact]
    split
    · exact ih
    · exact ih.orderedInsert a _

def occurrences {m k : ℕ} (F : Formula m k) : List (Fin m) :=
  (List.finRange k).bind fun j => [(F j).1.1,(F j).2.1.1,(F j).2.2.1]

theorem occurrence_count {m k : ℕ} (F : Formula m k) : (occurrences F).length = 3*k := by
  rw [occurrences,List.length_bind]
  simp [Function.comp_def,List.map_const,List.sum_replicate,Nat.mul_comm]

theorem occurrence_iff {m k : ℕ} (F : Formula m k) (v : Fin m) :
    v ∈ occurrences F ↔ v ∈ used F := by
  simp only [occurrences,List.mem_bind,List.mem_finRange,true_and,used,mem_image,mem_univ]
  constructor
  · rintro ⟨j,h⟩
    simp only [List.mem_cons,List.mem_singleton] at h
    rcases h with h|h|h
    · exact ⟨(j,0),by simpa [literal] using h.symm⟩
    · exact ⟨(j,1),by simpa [literal] using h.symm⟩
    · refine ⟨(j,2),?_⟩
      change (F j).2.2.1 = v
      simp only [List.not_mem_nil,or_false] at h
      exact h.symm
  · rintro ⟨⟨j,r⟩,rfl⟩
    refine ⟨j,?_⟩
    fin_cases r <;> simp [literal]

theorem compact_occurrences {m k : ℕ} (F : Formula m k) :
    (compact (occurrences F)).1 = (used F).sort (· ≤ ·) := by
  apply List.eq_of_perm_of_sorted _ (compact_sorted _) (Finset.sort_sorted ..)
  apply (List.perm_ext_iff_of_nodup (compact_nodup _) (sort_nodup ..)).mpr
  intro v
  exact (compact_mem _).trans ((occurrence_iff F v).trans (Finset.mem_sort _).symm)

theorem compact_budget {m k : ℕ} (F : Formula m k) :
    (compact (occurrences F)).2 ≤ 4*(3*k+1)^2 :=
  (compact_work _).trans_eq (by rw [occurrence_count])

end Grid.MatchCost
