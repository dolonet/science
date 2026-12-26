import Grid.IsolationApproximation

/-! Section 7.3. A greedy realization of the ranking, even when the binary
budget is much larger than the truth table. Each scan compares the current
maximum with the remaining values. Ties follow the chosen enumeration. -/
namespace Grid.Approximation
open Finset
variable {α : Type} [DecidableEq α] (w : α → ℕ)

def best (i : α) : List α → α
  | [] => i
  | j::l => best (if w i < w j then j else i) l

theorem best_spec (i : α) (l : List α) :
    best w i l ∈ i::l ∧ ∀ j ∈ i::l, w j ≤ w (best w i l) := by
  induction l generalizing i with
  | nil => simp [best]
  | cons j l ih =>
    rw [best]
    let t := if w i < w j then j else i
    obtain ⟨hb,h⟩ := ih t
    have hm := h t (List.mem_cons_self ..)
    have hi : w i ≤ w t := by dsimp only [t]; split <;> omega
    have hj : w j ≤ w t := by dsimp only [t]; split <;> omega
    refine ⟨?_,fun a ha => ?_⟩
    · rcases List.mem_cons.mp hb with e|e
      · change best w t l ∈ _
        rw [e]
        dsimp only [t]
        split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · rcases List.mem_cons.mp ha with rfl|hs
      · exact hi.trans hm
      rcases List.mem_cons.mp hs with rfl|hs
      · exact hj.trans hm
      exact h _ (List.mem_cons_of_mem _ hs)

noncomputable def select : ℕ → Finset α → Finset α × ℕ
  | 0,_ => (∅,0)
  | r+1,s =>
    let p := positive s w
    match p.toList with
    | [] => (∅,s.card)
    | i::l =>
      let a := best w i l
      let q := select r (s.erase a)
      (insert a q.1,s.card+l.length+q.2)

theorem select_spec (r : ℕ) (s : Finset α) :
    Top s w r (select w r s).1 ∧ (select w r s).2 ≤ 2*s.card^2 := by
  induction r generalizing s with
  | zero =>
    simp only [select]
    exact ⟨⟨empty_subset _,by simp,by simp⟩,Nat.zero_le _⟩
  | succ r ih =>
    rw [select]
    dsimp only
    cases he : (positive s w).toList with
    | nil =>
      have hp := congrArg List.length he
      simp only [length_toList,List.length_nil] at hp
      dsimp only
      exact ⟨⟨empty_subset _,by simp [hp],by simp⟩,by nlinarith⟩
    | cons i l =>
      let a := best w i l
      obtain ⟨has,hmax⟩ := best_spec w i l
      rw [← he,mem_toList] at has
      change a ∈ positive s w at has
      have ha := (mem_filter.mp has).1
      have hm (j : α) (hj : j ∈ s) : w j ≤ w a := by
        by_cases hw : 0 < w j
        · exact hmax j (he ▸ mem_toList.mpr (mem_filter.mpr ⟨hj,hw⟩ :
            j ∈ positive s w))
        omega
      obtain ⟨ht,hc⟩ := ih (s.erase a)
      let p := (select w r (s.erase a)).1
      have sub : p ⊆ s.erase a := ht.subset.trans (filter_subset _ _)
      have hne : a ∉ p := fun h => (mem_erase.mp (sub h)).1 rfl
      have hpos : positive (s.erase a) w = (positive s w).erase a := by
        ext j; simp [positive,and_assoc]
      have size : (positive s w).card = l.length+1 := by
        rw [← length_toList,he,List.length_cons]
      have le := card_le_card (filter_subset (fun j => 0 < w j) s)
      change (positive s w).card ≤ s.card at le
      change Top s w (r+1) (insert a p) ∧ s.card+l.length+(select w r (s.erase a)).2 ≤ _
      refine ⟨⟨insert_subset has ?_,?_,?_⟩,?_⟩
      · have hh := ht.subset
        rw [hpos] at hh
        exact hh.trans (erase_subset ..)
      · rw [card_insert_of_not_mem hne,show p.card = _ from ht.size,hpos,card_erase_of_mem has]
        omega
      · intro x hx y hy hn
        rw [mem_insert,not_or] at hn
        rcases mem_insert.mp hx with rfl|hx
        · exact hm _ hy
        · exact ht.beats _ hx _ (mem_erase.mpr ⟨hn.1,hy⟩) hn.2
      · have e := card_erase_add_one ha
        nlinarith

end Grid.Approximation
