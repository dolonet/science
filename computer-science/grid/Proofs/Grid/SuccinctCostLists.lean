import Grid.SuccinctCostSets

/-!
# Filtering and removing duplicates

For any two tests, one for retaining a record and one comparing two
records, traverse the input list from right to left. At each position scan
the retained suffix for a duplicate. One step combines both tests and one
selects the result list. A retained input record is linked in one step.
The same routine handles literals and terms.
-/
namespace Grid.SuccinctCost
open Finset
variable {α : Type} {B d e : ℕ} {P : α → Prop}
variable (keep : ∀ a, Test B d (P a)) (diff : ∀ a b : α, Test B e (a ≠ b))

def fresh (a : α) (l : List α) :=
  Test.scan (fun y => ((diff a y).value,(diff a y).steps)) l

theorem fresh_spec (a : α) (l : List α) : (fresh diff a l).1 = true ↔ a ∉ l := by
  rw [fresh, Test.scan_spec]
  simp only [Test.correct]
  exact ⟨fun h ha => h a ha rfl,fun h b hb e => h (e.symm ▸ hb)⟩

def pack : List α → List α × ℕ
  | [] => ([],1)
  | a::l =>
    let r := pack l
    let k := keep a
    let f := fresh diff a r.1
    (if k.value && f.1 then a::r.1 else r.1,r.2+k.steps+f.2+3)

theorem pack_spec (l : List α) :
    (pack keep diff l).1.Nodup ∧ (pack keep diff l).1.length ≤ l.length ∧
    ∀ x, x ∈ (pack keep diff l).1 ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    simp only [pack,Bool.and_eq_true,Test.correct,fresh_spec]
    split
    · rename_i h
      simp only [Bool.and_eq_true,Test.correct,fresh_spec] at h
      refine ⟨List.nodup_cons.mpr ⟨h.2,ih.1⟩,Nat.succ_le_succ ih.2.1,fun x => ?_⟩
      simp only [List.mem_cons,ih.2.2]
      exact ⟨fun hx => hx.elim (fun e => ⟨Or.inl e,e.symm ▸ h.1⟩)
          (fun hh => ⟨Or.inr hh.1,hh.2⟩),
        fun hx => hx.1.elim Or.inl (fun hh => Or.inr ⟨hh,hx.2⟩)⟩
    · rename_i h
      simp only [Bool.and_eq_true,Test.correct,fresh_spec] at h
      refine ⟨ih.1,ih.2.1.trans (Nat.le_succ _),fun x => ?_⟩
      simp only [List.mem_cons,ih.2.2]
      refine ⟨fun hx => ⟨Or.inr hx.1,hx.2⟩,fun hx => ?_⟩
      rcases hx with ⟨rfl|hm,hx⟩
      · exact (ih.2.2 _).mp (by by_contra hn; exact h ⟨hx,hn⟩)
      · exact ⟨hm,hx⟩

theorem pack_cost (l : List α) (h : l.length ≤ B) :
    (pack keep diff l).2 ≤ 1+l.length*((B+4)^d+B*((B+4)^e+1)+4) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    simp only [List.length_cons] at h
    have hl := (pack_spec keep diff l).2.1.trans (show l.length ≤ B by omega)
    have hc : (fresh diff a (pack keep diff l).1).2 ≤ B*((B+4)^e+1)+1 :=
      (Test.scan_steps (fun y => ((diff a y).value,(diff a y).steps)) _ (k:=(B+4)^e)
        (fun y => (diff a y).bound)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
    have hk := (keep a).bound
    specialize ih (by omega)
    simp only [pack,List.length_cons,Nat.succ_mul]
    omega

end Grid.SuccinctCost
