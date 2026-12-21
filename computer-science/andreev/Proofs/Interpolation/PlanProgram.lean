import GatePlan

namespace Andreev.Bit

open Andreev.Unroll

variable {n : ℕ} {V A : Type}

private theorem order_input (e : Numbering V) (i : Fin n) :
    ((PlanWire.order n e).rank (.inl i)).val = i.val := by
  rw [PlanWire.order, Numbering.rank_inl]
  rfl

private theorem order_zero (e : Numbering V) :
    ((PlanWire.order n e).rank (.inr (.inl ()))).val = n := by
  rw [PlanWire.order, Numbering.rank_inr, Numbering.rank_inl]
  change n + (finOneEquiv.symm ()).val = n
  rw [Fin.fin_one_eq_zero (finOneEquiv.symm ())]
  rfl

private theorem order_gate (e : Numbering V) (v : V) :
    ((PlanWire.order n e).rank (.inr (.inr v))).val = n + 1 + (e.rank v).val := by
  rw [PlanWire.order, Numbering.rank_inr, Numbering.rank_inr]
  change n + (1 + (e.rank v).val) = n + 1 + (e.rank v).val
  rw [Nat.add_assoc]

variable (p : GatePlan A n V) (e : Numbering V)
  (lt : ∀ u v, p.key u < p.key v → (e.rank u).val < (e.rank v).val)

private theorem port_rank_lt (t : Fin e.size) (a : A) :
    ((PlanWire.order n e).rank (p.ports (e.elem t) a)).val < n + 1 + t.val := by
  cases hp : p.ports (e.elem t) a with
  | inl i =>
    rw [order_input]
    have hi := i.isLt
    omega
  | inr w =>
    cases w with
    | inl u =>
      cases u
      rw [order_zero]
      omega
    | inr v =>
      rw [order_gate]
      have hr := lt v (e.elem t) (p.earlier (e.elem t) a v hp)
      change (e.rank v).val < (e.elem.symm (e.elem t)).val at hr
      rw [e.elem.symm_apply_apply] at hr
      omega

variable (a0 : A)

/-- Put the gates in numbered order and finish with a block that copies the output. -/
def GatePlan.program : Program A n (e.size + 1) where
  ports t a :=
    if h : t.val < e.size then
      ⟨((PlanWire.order n e).rank (p.ports (e.elem ⟨t.val, h⟩) a)).val,
        port_rank_lt p e lt ⟨t.val, h⟩ a⟩
    else
      ⟨n + 1 + (e.rank p.out).val, by
        have hr := (e.rank p.out).isLt
        omega⟩
  table t :=
    if h : t.val < e.size then p.table (e.elem ⟨t.val, h⟩) else fun x => x a0

theorem GatePlan.program_table (t : Fin (e.size + 1)) :
    (p.program e lt a0).table t =
      if h : t.val < e.size then p.table (e.elem ⟨t.val, h⟩) else fun x => x a0 := rfl

theorem GatePlan.program_ports_val (t : Fin (e.size + 1)) (a : A) :
    ((p.program e lt a0).ports t a).val =
      if h : t.val < e.size then ((PlanWire.order n e).rank (p.ports (e.elem ⟨t.val, h⟩) a)).val
      else n + 1 + (e.rank p.out).val := by
  by_cases h : t.val < e.size
  · simp only [GatePlan.program, dif_pos h]
  · simp only [GatePlan.program, dif_neg h]

private theorem sourceValue_block (x : Fin n → Bool) (z : ℕ → Bool) (j : ℕ) :
    sourceValue x z (n + 1 + j) = z j := by
  have hlt : ¬ n + 1 + j < n := by omega
  have hne : n + 1 + j ≠ n := by omega
  simp only [sourceValue, dif_neg hlt, if_neg hne, Nat.add_sub_cancel_left]

private theorem sourceValue_order (x : Fin n → Bool) (z : ℕ → Bool) (w : PlanWire n V) :
    sourceValue x z ((PlanWire.order n e).rank w).val =
      planValue x (fun v => z (e.rank v).val) w := by
  cases w with
  | inl i =>
    rw [order_input]
    simp only [sourceValue, dif_pos i.isLt, planValue]
  | inr w =>
    cases w with
    | inl u =>
      cases u
      rw [order_zero]
      simp [sourceValue, planValue]
    | inr v =>
      rw [order_gate, sourceValue_block]
      rfl

theorem GatePlan.program_value (x : Fin n → Bool) (z : ℕ → Bool)
    (h : (p.program e lt a0).Agrees x z) :
    p.Valid x (fun v => z (e.rank v).val) ∧ z e.size = z (e.rank p.out).val := by
  constructor
  · intro v
    let t : Fin (e.size + 1) := ⟨(e.rank v).val, Nat.lt_succ_of_lt (e.rank v).isLt⟩
    have ht : t.val < e.size := (e.rank v).isLt
    have he : e.elem (⟨t.val, ht⟩ : Fin e.size) = v := e.elem.apply_symm_apply v
    simpa only [GatePlan.program_table, GatePlan.program_ports_val, dif_pos ht, he,
      sourceValue_order] using h t
  · let t : Fin (e.size + 1) := ⟨e.size, Nat.lt_succ_self _⟩
    have ht : ¬ t.val < e.size := Nat.lt_irrefl _
    simpa only [GatePlan.program_table, GatePlan.program_ports_val, dif_neg ht,
      sourceValue_block] using h t

theorem GatePlan.valid_unique {x : Fin n → Bool} {z z' : V → Bool}
    (h : p.Valid x z) (h' : p.Valid x z') : z = z' := by
  have uniqueAt : ∀ k : ℕ, ∀ v, p.key v = k → z v = z' v := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih v hv
    rw [h v, h' v]
    apply congrArg (p.table v)
    funext a
    cases hp : p.ports v a with
    | inl i => rfl
    | inr w =>
      cases w with
      | inl u => rfl
      | inr w =>
        exact ih (p.key w) (hv ▸ p.earlier v a w hp) w rfl
  exact funext fun v => uniqueAt (p.key v) v rfl

#print axioms GatePlan.program
#print axioms GatePlan.program_table
#print axioms GatePlan.program_ports_val
#print axioms GatePlan.program_value
#print axioms GatePlan.valid_unique

end Andreev.Bit
