import FrozenRun

namespace Andreev.Unroll

open Turing

/-- Each column stores current control, plus a symbol or absence for every stack. -/
abbrev Column (m : FinTM2) := (Option m.Λ × m.σ) × (∀ k, Option (m.Γ k))

def column (m : FinTM2) (c : m.Cfg) (j : ℕ) : Column m :=
  ((c.l,c.var),fun k => (c.stk k).get? j)

def columnFintype (m : FinTM2) (h : ∀ k, Fintype (m.Γ k)) : Fintype (Column m) := by
  letI := m.ΛFin
  letI := m.σFin
  letI := m.kFin
  letI := h
  unfold Column
  infer_instance

abbrev Slot (d : ℕ) := Unit ⊕ Fin d ⊕ Fin (2*d+1)

def locate (d j : ℕ) : Slot d → ℕ
  | .inl _ => j
  | .inr (.inl t) => t.val
  | .inr (.inr u) => d + (j - u.val)

def zone (d j : ℕ) : Fin (2*d+1) := ⟨min j (2*d),by omega⟩

def depthBound (m : FinTM2) : ℕ := by
  letI := m.ΛFin
  exact Finset.univ.sup (fun l => budget (m.m l))

theorem budget_le (m : FinTM2) (l : m.Λ) : budget (m.m l) ≤ depthBound m := by
  letI := m.ΛFin
  exact Finset.le_sup (f := fun t => budget (m.m t)) (Finset.mem_univ l)

private theorem readFront {A : Type} (s : List A) (d : ℕ) :
    (List.ofFn (fun t : Fin d => s.get? t.val)).filterMap id = s.take d := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ]
    cases s with
    | nil =>
      have h := ih []
      simp only [List.get?_nil, List.take_nil] at h
      simpa using h
    | cons a xs =>
      simp only [Fin.val_zero, List.get?_cons_zero, Fin.val_succ, List.get?_cons_succ]
      simp [ih xs]

def localRule (m : FinTM2) (d : ℕ) (z : Fin (2*d+1)) (v : Slot d → Column m) : Column m :=
  let center := v (.inl ())
  match center.1.1 with
  | none => center
  | some l =>
    let stacks := fun k =>
      (List.ofFn (fun t : Fin d => (v (.inr (.inl t))).2 k)).filterMap id
    let front := TM2.stepAux (m.m l) center.1.2 stacks
    ((front.l,front.var),fun k =>
      let s := front.stk k
      if z.val < s.length then s.get? z.val
      else (v (.inr (.inr ⟨min s.length (2*d), by omega⟩))).2 k)

theorem localRule_step (m : FinTM2) (d : ℕ) (h : ∀ l, budget (m.m l) ≤ d)
    (c : m.Cfg) (j : ℕ) :
    localRule m d (zone d j) (fun u => column m c (locate d j u)) =
      column m (frozen m c) j := by
  cases c with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l =>
      change _ = column m (TM2.stepAux (m.m l) v S) j
      dsimp only [localRule, column, locate, zone]
      simp only [readFront]
      apply Prod.ext
      · simp only [stepAux_take (m.m l) v S d (h l), appendSuffix]
      · funext k
        dsimp only
        rw [stepAux_local_cell (m.m l) v S d (h l)]
        have b := stepAux_front_bound (m.m l) v S d (h l) k
        rw [min_eq_left b]
        split
        · rename_i h1
          rw [if_pos (by omega), min_eq_left (by omega : j ≤ 2*d)]
        · rw [if_neg (by omega)]

#print axioms budget_le
#print axioms localRule_step

end Andreev.Unroll
