import Grid.FiniteSlice

/-! List operations used by polynomial enumeration and selection. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

theorem width_append (l t : List α) : width (l ++ t) = width l + width t := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,cons_width,ih]; omega

theorem member_width {l : List α} {x : α} (h : x ∈ l) : width x+1 ≤ width l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cons_width]
    rcases List.mem_cons.mp h with he|hm
    · rw [he]; omega
    · exact (ih hm).trans (Nat.le_add_left ..)

theorem filter_width (l : List α) (p : α → Bool) : width (l.filter p) ≤ width l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [List.filter_cons,cons_width]
    split
    · rw [cons_width]; omega
    · omega

namespace Realized
variable {l r : α → List β}

theorem append (hl : Realized l) (hr : Realized r) :
    Realized (fun x => l x ++ r x) := by
  let v (p : α × β × List β) := p.2.1 :: p.2.2
  have hv : Realized v := snd.left.cons snd.right
  have hc : Increments v 1 1 := by
    intro x a s; simp only [v,cons_width,one_mul,pow_one]; omega
  apply (hl.foldr hr hv hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.cons_append,ih]

theorem filter {v : α × β → Bool} (hl : Realized l) (hv : Realized v) :
    Realized (fun x => (l x).filter (fun a => v (x,a))) := by
  let u (p : α × β × List β) :=
    if v (p.1,p.2.1) then p.2.1::p.2.2 else p.2.2
  have hu : Realized u := (hv.comp (fst.pair snd.left)).branch (snd.left.cons snd.right) snd.right
  have hc : Increments u 1 1 := by
    intro x a s
    simp only [u,one_mul,pow_one]
    split
    · rw [cons_width]; omega
    · omega
  apply (hl.foldr (const []) hu hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.filter_cons,ih]

theorem flatten {u : α → List (List β)} (h : Realized u) :
    Realized (fun x => (u x).join) := by
  let v (p : α × List β × List β) := p.2.1 ++ p.2.2
  have hv : Realized v := snd.left.append snd.right
  have hc : Increments v 1 1 := by
    intro x a s; simp only [v,width_append,one_mul,pow_one]; omega
  apply (h.foldr (const []) hv hc).congr
  intro x; induction u x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.join_cons,ih]

theorem bind {u : α × β → List γ} (hl : Realized l) (h : Realized u) :
    Realized (fun x => (l x).bind (fun i => u (x,i))) :=
  (hl.map h).flatten

theorem product {t : α → List γ} (hl : Realized l) (ht : Realized t) :
    Realized (fun x => (l x).product (t x)) := by
  have h : Realized (fun z : α × β => (t z.1).map (fun c => (z.2,c))) :=
    (ht.comp fst).map (fst.right.pair snd)
  exact hl.bind h

end Realized
end Grid.FiniteProgram
