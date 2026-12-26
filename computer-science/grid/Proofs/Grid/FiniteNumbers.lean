import Grid.FiniteList

/-! Binary arithmetic traversals. Range generation uses an existing
list as a clock, and never unfolds a possibly exponential numeral. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Realized
variable {f : α → β} {g : α → γ}

theorem toNat {p : α → Bool} (h : Realized p) : Realized (fun x => (p x).toNat) := by
  apply (h.branch (const 1) (const 0)).congr
  intro x; cases p x <;> rfl

theorem prod {l : α → List ℕ} (hl : Realized l) : Realized (fun x => (l x).prod) := by
  let v (p : α × ℕ × ℕ) := p.2.1*p.2.2
  have hv : Realized v := snd.left.mul snd.right
  have hc : Increments v 1 1 := by
    intro x a s
    have hh := arithmetic_size .times a s
    simp only [v,num_width,Op.act,pow_one,one_mul] at hh ⊢
    omega
  apply (hl.foldr (const 1) hv hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.prod_cons,ih]

theorem little {l : α → List Bool} (hl : Realized l) :
    Realized (fun x => Pipeline.little (l x)) := by
  let v (p : α × Bool × ℕ) := 2*p.2.2+p.2.1.toNat
  have hv : Realized v := ((const 2).mul snd.right).add snd.left.toNat
  have hc : Increments v 1 0 := by
    intro x a s
    simp only [v,num_width,pow_zero,one_mul]
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self s
    have h : a.toNat ≤ 1 := by cases a <;> decide
    omega
  apply (hl.foldr (const 0) hv hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,Pipeline.little,ih]

theorem min {a b : α → ℕ} (ha : Realized a) (hb : Realized b) :
    Realized (fun x => Min.min (a x) (b x)) := by
  apply ((ha.le hb).branch ha hb).congr
  intro x; simp only [min_def,decide_eq_true_eq]

private def pushIndex (p : List β × β × List ℕ) :=
  Min.min p.2.2.length p.1.length :: p.2.2

private theorem indices (l t : List β) (h : t.length ≤ l.length) :
    t.foldl (fun s i => pushIndex (l,i,s)) [] = (List.range t.length).reverse := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih =>
    rw [List.length_append,List.length_singleton] at h
    rw [List.foldl_append,ih (by omega),List.length_append,List.length_singleton,
      List.range_succ,List.reverse_append]
    simp only [List.foldl_cons,List.foldl_nil,pushIndex,List.length_reverse,List.length_range,
      min_eq_left (show t.length ≤ l.length by omega)]
    rfl

theorem rangeLen {l : α → List β} (hl : Realized l) :
    Realized (fun x => List.range (l x).length) := by
  have hv : Realized (pushIndex (β:=β)) := (snd.right.len.min fst.len).cons snd.right
  have hc : Increments (pushIndex (β:=β)) 1 1 := by
    intro x a s
    have hm := (BookTape.size_le_nat _).trans ((min_le_right s.length x.length).trans (length_le x))
    simp only [pushIndex,cons_width,num_width,pow_one,one_mul]
    omega
  have h := (ident.fold (const []) hv hc).reverse
  apply (h.comp hl).congr
  intro x
  rw [indices _ _ le_rfl,List.reverse_reverse]

end Realized
end Grid.FiniteProgram
