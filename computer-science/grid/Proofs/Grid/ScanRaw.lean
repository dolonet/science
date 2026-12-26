import Grid.ScanTheorem
import Grid.SuccinctCostRaw

/-! Address input terms by their occurrence in the original listing.
The same clean term can have many addresses. Boolean quantification over
the addresses is insensitive to those repetitions. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost Signed
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def consistent (t : Raw ι B) :=
  t.pos.all (fun a => t.neg.all (fun b => decide (a ≠ b)))

theorem consistent_iff (t : Raw ι B) :
    consistent t = true ↔ Disjoint t.term.pos t.term.neg := by
  simp [consistent,List.all_eq_true,Raw.term,disjoint_left]

abbrev RawIndex (l : List (Raw ι B)) :=
  {i : Fin l.length // consistent (l.get i) = true}

def fetch (i : RawIndex l) : ↥(prune (input l)) :=
  ⟨(l.get i.val).term,mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩),
      (consistent_iff _).mp i.property⟩⟩

theorem fetch_onto (l : List (Raw ι B)) : Function.Surjective (@fetch ι _ B l) := by
  rintro ⟨t,ht⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨⟨i,(consistent_iff _).mpr hc⟩,rfl⟩

theorem fetch_all (l : List (Raw ι B)) (P : ↥(prune (input l)) → Prop) :
    (∀ i : RawIndex l, P (fetch i)) ↔ ∀ t, P t :=
  ((fetch_onto l).forall (p := P)).symm

theorem fetch_any (l : List (Raw ι B)) (P : ↥(prune (input l)) → Prop) :
    (∃ i : RawIndex l, P (fetch i)) ↔ ∃ t, P t :=
  ((fetch_onto l).exists (p := P)).symm

theorem fetch_point (i : RawIndex l) (x : Point ι) :
    (x ∈ (fetch i).val.pos ↔ (l.get i.val).pos.any (fun y => decide (y = x)) = true) ∧
    (x ∈ (fetch i).val.neg ↔ (l.get i.val).neg.any (fun y => decide (y = x)) = true) := by
  simp [List.any_eq_true,fetch,Raw.term]

theorem raw_correct (h : Listing X l) :
    Clean X (prune (input l)) ∧ models X (prune (input l)) = models X (input l) ∧
      (prune (input l)).card ≤ B := by
  obtain ⟨hc,he,hb⟩ := clean_prune h.onScreen
  exact ⟨hc,he,hb.trans ((List.toFinset_card_le _).trans (by simpa using h.terms))⟩

end Grid.Scan
