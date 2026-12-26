import Grid.FiniteNumbers

/-! Slicing a list at an arbitrary binary index. A huge index costs
no more iterations than the length of the list. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Realized
variable {f : α → β} {g : α → γ}

variable {l : α → List β} {a : α → ℕ}

theorem tail (hl : Realized l) : Realized (fun x => (l x).tail) := by
  apply (hl.split.casesOpt (const []) snd.right).congr
  intro x; cases l x <;> rfl

theorem head (hl : Realized l) : Realized (fun x => (l x).head?) := by
  apply (hl.get (const 0)).congr
  intro x; cases l x <;> rfl

theorem drop (hl : Realized l) (ha : Realized a) :
    Realized (fun x => (l x).drop (a x)) := by
  let v (p : α × ℕ × List β) := if decide (p.2.1+1 ≤ a p.1) then p.2.2.tail else p.2.2
  have hv : Realized v :=
    (((snd.left.add (const 1)).le (ha.comp fst))).branch snd.right.tail snd.right
  have hc : Increments v 0 0 := by
    intro x i s
    simp only [v,decide_eq_true_eq,zero_mul,add_zero]
    split
    · cases s with
      | nil => exact le_rfl
      | cons b s => rw [List.tail_cons,cons_width]; omega
    · exact le_rfl
  apply (hl.rangeLen.fold hl hv hc).congr
  intro x
  have hr (m : ℕ) : (List.range m).foldl (fun s i => v (x,i,s)) (l x) =
      (l x).drop (Min.min m (a x)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.foldl_append,ih]
      simp only [List.foldl_cons,List.foldl_nil,v,decide_eq_true_eq]
      split
      · next h =>
          rw [min_eq_left h,min_eq_left (show m ≤ a x by omega),← List.drop_one,List.drop_drop,
            Nat.add_comm]
      · next h =>
          rw [min_eq_right (by omega : a x ≤ m+1),min_eq_right (by omega : a x ≤ m)]
  rw [hr]
  by_cases h : a x ≤ (l x).length
  · rw [min_eq_right h]
  · have hh := Nat.le_of_not_ge h
    rw [min_eq_left hh,List.drop_eq_nil_of_le le_rfl,List.drop_eq_nil_of_le hh]

theorem take (hl : Realized l) (ha : Realized a) :
    Realized (fun x => (l x).take (a x)) := by
  apply ((ha.le hl.len).branch (hl.reverse.drop (hl.len.sub ha)).reverse hl).congr
  intro x
  simp only [decide_eq_true_eq]
  split
  · next h =>
      have he := List.reverse_take (xs:=(l x).reverse) (a x) (by rwa [List.length_reverse])
      rw [List.reverse_reverse,List.length_reverse] at he
      exact he.symm
  · next h => simpa [List.drop_eq_nil_of_le (Nat.le_of_not_ge h)] using
      (List.take_append_drop (a x) (l x)).symm

theorem eqBits {u v : α → List Bool} (hu : Realized u) (hv : Realized v) :
    Realized (fun x => decide (u x = v x)) := by
  have unique (s t : List Bool) (h : s.length = t.length)
      (e : Pipeline.little s = Pipeline.little t) : s = t := by
    induction s generalizing t with
    | nil => cases t <;> simp_all
    | cons a s ih =>
      cases t with
      | nil => simp at h
      | cons b t =>
        simp only [List.length_cons] at h
        rw [Pipeline.little,Pipeline.little] at e
        have ha : a.toNat ≤ 1 := by cases a <;> decide
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hab : a.toNat = b.toNat := by omega
        have he : a = b := by cases a <;> cases b <;> first | rfl | contradiction
        rw [he,ih t (by omega) (by omega)]
  apply ((hu.len.eqNum hv.len).and (hu.little.eqNum hv.little)).congr
  intro x; apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => unique _ _ h.1 h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

end Realized
end Grid.FiniteProgram
