import WitnessClasses

open Turing Andreev.Bit Andreev.Network Function

namespace Andreev.Unroll

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

def budget : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => budget q + 1
  | .branch _ q r => max (budget q) (budget r)
  | .goto _ | .halt => 0

def appendSuffix (c : TM2.Cfg Γ Λ σ) (tail : ∀ k, List (Γ k)) : TM2.Cfg Γ Λ σ :=
  ⟨c.l,c.var,fun k => c.stk k ++ tail k⟩

private theorem append_update (front tail : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    update (fun i => front i ++ tail i) k (l ++ tail k) =
      fun i => update front k l i ++ tail i := by
  funext i
  by_cases e : i = k
  · subst i
    simp only [update_same]
  · simp only [update_noteq e]

private theorem head_suffix {α : Type*} (p t : List α) (h : t ≠ [] → 0 < p.length) :
    (p ++ t).head? = p.head? := by
  cases p with
  | nil =>
    have et : t = [] := by by_contra ht; simpa using h ht
    simp [et]
  | cons a p => rfl

private theorem tail_suffix {α : Type*} (p t : List α) (h : t ≠ [] → 0 < p.length) :
    (p ++ t).tail = p.tail ++ t := by
  cases p with
  | nil =>
    have et : t = [] := by by_contra ht; simpa using h ht
    simp [et]
  | cons a p => rfl

/-- The selected statement changes only a bounded prefix. -/
theorem stepAux_append (q : TM2.Stmt Γ Λ σ) (v : σ) (front tail : ∀ k, List (Γ k))
    (h : ∀ k, tail k ≠ [] → budget q ≤ (front k).length) :
    TM2.stepAux q v (fun k => front k ++ tail k) = appendSuffix (TM2.stepAux q v front) tail := by
  induction q generalizing v front with
  | push k f q ih =>
    simp only [TM2.stepAux]
    change TM2.stepAux q v (update (fun i => front i ++ tail i) k ((f v :: front k) ++ tail k)) = _
    rw [append_update]
    apply ih
    intro i hi
    by_cases e : i = k
    · subst i
      simp only [update_same, List.length_cons]
      have b := h k hi
      simp only [budget] at b
      omega
    · rw [update_noteq e]
      have b := h i hi
      simp only [budget] at b
      omega
  | peek k f q ih =>
    have pos (hk : tail k ≠ []) : 0 < (front k).length := by
      have b := h k hk
      simp only [budget] at b
      omega
    simp only [TM2.stepAux, head_suffix _ _ pos]
    apply ih
    intro i hi
    have b := h i hi
    simp only [budget] at b
    omega
  | pop k f q ih =>
    have pos (hk : tail k ≠ []) : 0 < (front k).length := by
      have b := h k hk
      simp only [budget] at b
      omega
    simp only [TM2.stepAux, head_suffix _ _ pos, tail_suffix _ _ pos]
    rw [append_update]
    apply ih
    intro i hi
    have b := h i hi
    simp only [budget] at b
    by_cases e : i = k
    · subst i
      rw [update_same, List.length_tail]
      omega
    · rw [update_noteq e]
      omega
  | load f q ih =>
    simp only [TM2.stepAux]
    apply ih
    intro i hi
    have b := h i hi
    simp only [budget] at b
    omega
  | branch f q r ihq ihr =>
    simp only [TM2.stepAux]
    cases f v
    · simp only [cond_false]
      apply ihr
      intro i hi
      exact (le_max_right _ _).trans (h i hi)
    · simp only [cond_true]
      apply ihq
      intro i hi
      exact (le_max_left _ _).trans (h i hi)
  | goto f => rfl
  | halt => rfl

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + budget q := by
  induction q generalizing v S with
  | push j f q ih =>
    simp only [TM2.stepAux, budget]
    have b := ih v (update S j (f v :: S j))
    by_cases e : k = j
    · subst k
      simp only [update_same, List.length_cons] at b
      omega
    · simp only [update_noteq e] at b
      omega
  | pop j f q ih =>
    simp only [TM2.stepAux, budget]
    have b := ih (f v (S j).head?) (update S j (S j).tail)
    by_cases e : k = j
    · subst k
      simp only [update_same, List.length_tail] at b
      omega
    · simp only [update_noteq e] at b
      omega
  | peek j f q ih =>
    simp only [TM2.stepAux, budget]
    have b := ih (f v (S j).head?) S
    omega
  | load f q ih =>
    simp only [TM2.stepAux, budget]
    have b := ih (f v) S
    omega
  | branch f q r ihq ihr =>
    simp only [TM2.stepAux, budget]
    cases f v
    · simp only [cond_false]
      exact (ihr v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [cond_true]
      exact (ihq v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => rfl
  | halt => rfl

/-- Read only the first `d` cells on each stack when selecting the new prefix. -/
theorem stepAux_take (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (d : ℕ) (b : budget q ≤ d) :
    TM2.stepAux q v S = appendSuffix (TM2.stepAux q v (fun k => (S k).take d))
      (fun k => (S k).drop d) := by
  have h (k : K) (hn : (S k).drop d ≠ []) : budget q ≤ ((S k).take d).length := by
    have hl := List.length_pos_iff_ne_nil.mpr hn
    rw [List.length_drop] at hl
    rw [List.length_take, min_eq_left (by omega)]
    exact b
  convert stepAux_append q v _ _ h using 2
  funext k
  exact (List.take_append_drop d (S k)).symm

theorem stepAux_local_cell (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (d : ℕ) (b : budget q ≤ d) (k : K) (i : ℕ) :
    let front := (TM2.stepAux q v (fun k => (S k).take d)).stk k
    ((TM2.stepAux q v S).stk k).get? i =
      if i < front.length then front.get? i else (S k).get? (d + (i - front.length)) := by
  dsimp only
  rw [stepAux_take q v S d b]
  change (_ ++ (S k).drop d).get? i = _
  split
  · rename_i h
    exact List.get?_append h
  · rename_i h
    rw [List.get?_append_right (Nat.le_of_not_gt h), List.get?_drop]

theorem stepAux_front_bound (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (d : ℕ) (b : budget q ≤ d) (k : K) :
    ((TM2.stepAux q v (fun k => (S k).take d)).stk k).length ≤ 2*d := by
  have h := stepAux_length q v (fun k => (S k).take d) k
  rw [List.length_take] at h
  have hm := Nat.min_le_left d (S k).length
  omega

#print axioms stepAux_append
#print axioms stepAux_length
#print axioms stepAux_take
#print axioms stepAux_local_cell
#print axioms stepAux_front_bound

end Andreev.Unroll
