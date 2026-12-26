import Grid.CookBitMatchingRun

/-! Compact sparse variable names without converting them to natural
numbers in the comparison loop. Words are little endian and may have
unused highest zeroes. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau

def wordLE (x y : List Bool) : Scan Bool :=
  let step := subtract false y x
  ⟨!step.value.borrow,step.visits+1⟩

@[simp] theorem wordLE_value (x y : List Bool) :
    (wordLE x y).value = decide (value x ≤ value y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [wordLE,Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (subtract_borrow y x)).trans Nat.not_lt

theorem wordLE_cost (x y : List Bool) :
    (wordLE x y).visits ≤ 11*(x.length+y.length)+2 := by
  have h := subtract_visits false y x
  simp only [wordLE]
  omega

def insertWord (w : List Bool) : List (List Bool) → Scan (List (List Bool))
  | [] => ⟨[w],2⟩
  | x :: xs =>
    let step := wordLE w x
    if step.value then ⟨w::x::xs,step.visits+3⟩
    else
      let tail := insertWord w xs
      ⟨x::tail.value,step.visits+tail.visits+3⟩

theorem insertWord_value (w : List Bool) (xs : List (List Bool)) :
    (insertWord w xs).value.map value = List.orderedInsert (· ≤ ·) (value w) (xs.map value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertWord,List.map_cons,List.orderedInsert,wordLE_value]
    by_cases h : value w ≤ value x <;> simp [h,ih]

theorem insertWord_mem (w : List Bool) (xs : List (List Bool)) {v : List Bool}
    (hv : v ∈ (insertWord w xs).value) : v = w ∨ v ∈ xs := by
  induction xs with
  | nil => exact Or.inl (List.mem_singleton.mp hv)
  | cons x xs ih =>
    simp only [insertWord] at hv
    split at hv
    · simpa only [List.mem_cons] using hv
    · rcases List.mem_cons.mp hv with h|h
      · exact Or.inr (h ▸ List.mem_cons_self _ _)
      · exact (ih h).imp id (List.mem_cons_of_mem _)

theorem insertWord_length (w : List Bool) (xs : List (List Bool)) :
    (insertWord w xs).value.length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertWord]
    split <;> simp [ih,Nat.add_comm]

theorem insertWord_cost (w : List Bool) (xs : List (List Bool)) {W : ℕ}
    (hw : w.length ≤ W) (hx : ∀ x ∈ xs, x.length ≤ W) :
    (insertWord w xs).visits ≤ xs.length*(22*W+5)+2 := by
  induction xs with
  | nil => simp [insertWord]
  | cons x xs ih =>
    have h := (wordLE_cost w x).trans (show 11*(w.length+x.length)+2 ≤ 22*W+2 by
      have := hx x (List.mem_cons_self _ _)
      omega)
    have ht := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hz : 0 ≤ xs.length*(22*W+5) := Nat.zero_le _
    simp only [insertWord,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
    split <;> (dsimp only; omega)

def includesWord (w : List Bool) (xs : List (List Bool)) : Bool × ℕ :=
  anyScan (fun v => let t := equal w v; (t.value,t.visits)) xs

theorem includesWord_value (w : List Bool) (xs : List (List Bool)) :
    (includesWord w xs).1 = decide (value w ∈ xs.map value) := by
  apply Bool.eq_iff_iff.mpr
  simp only [includesWord,anyScan_value,List.any_eq_true,equal_value,decide_eq_true_eq,List.mem_map]
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,he.symm⟩,fun ⟨x,hx,he⟩ => ⟨x,hx,he.symm⟩⟩

theorem includesWord_cost (w : List Bool) (xs : List (List Bool)) {W : ℕ}
    (hw : w.length ≤ W) (hx : ∀ x ∈ xs, x.length ≤ W) :
    (includesWord w xs).2 ≤ xs.length*(44*W+7)+1 := by
  unfold includesWord
  let f := fun v => let t := equal w v; (t.value,t.visits)
  have H := anyScan_bound f xs (K:=44*W+5) (fun v hv => (equal_visits w v).trans (by have := hx v hv; omega))
  exact H.trans (Nat.add_le_add_right ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by omega))) 1)

def compactWords : List (List Bool) → Scan (List (List Bool))
  | [] => ⟨[],1⟩
  | w::ws =>
    let tail := compactWords ws
    let found := includesWord w tail.value
    if found.1 then ⟨tail.value,tail.visits+found.2+3⟩
    else
      let ins := insertWord w tail.value
      ⟨ins.value,tail.visits+found.2+ins.visits+3⟩

theorem compactWords_value (xs : List (List Bool)) :
    (compactWords xs).value.map value = (compact (xs.map value)).1 := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [compactWords,compact,List.map_cons,includesWord_value,ih]
    by_cases h : value w ∈ (compact (ws.map value)).1
    · simp [h,ih]
    · simp [h,insertWord_value,ih]

theorem compactWords_length (xs : List (List Bool)) :
    (compactWords xs).value.length ≤ xs.length := by
  have h := congrArg List.length (compactWords_value xs)
  simp only [List.length_map] at h
  rw [h]
  exact (compact_length _).trans_eq (List.length_map _ _)

theorem compactWords_preserve (xs : List (List Bool)) {w : List Bool}
    (h : w ∈ (compactWords xs).value) : w ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [compactWords] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases insertWord_mem x _ h with rfl|hh
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (ih hh)

def compactWordCharge (U L : ℕ) := L*(L*(44*U+7)+L*(22*U+5)+6)+1

theorem compactWords_cost_at (xs : List (List Bool)) {W L : ℕ}
    (h : ∀ x ∈ xs, x.length ≤ W) (hL : xs.length ≤ L) :
    (compactWords xs).visits ≤ xs.length*(L*(44*W+7)+L*(22*W+5)+6)+1 := by
  induction xs with
  | nil => simp [compactWords]
  | cons w ws ih =>
    let tail := compactWords ws
    let V := L*(44*W+7)+L*(22*W+5)+6
    have hw := h w (List.mem_cons_self _ _)
    have hlen : ws.length ≤ L := (Nat.le_succ _).trans hL
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hlen
    have htlen := (compactWords_length ws).trans hlen
    have htfit : ∀ x ∈ tail.value, x.length ≤ W :=
      fun x hx => h x (List.mem_cons_of_mem _ (compactWords_preserve ws hx))
    have hi := (includesWord_cost w tail.value hw htfit).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ htlen) 1)
    have hj := (insertWord_cost w tail.value hw htfit).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ htlen) 2)
    change tail.visits ≤ ws.length*V+1 at ht
    change (compactWords (w::ws)).visits ≤ (ws.length+1)*V+1
    rw [Nat.add_mul,one_mul]
    simp only [compactWords,show compactWords ws = tail from rfl]
    dsimp only [V] at *
    split <;> dsimp only <;> omega

theorem compactWords_cost (xs : List (List Bool)) {W : ℕ} (h : ∀ x ∈ xs, x.length ≤ W) :
    (compactWords xs).visits ≤ compactWordCharge W xs.length := by
  have H := compactWords_cost_at xs h (le_refl xs.length)
  simpa only [compactWordCharge] using H

end Grid.BudgetRun
