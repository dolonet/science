import Grid.FiniteBranch

/-! A loop has one independent, fixed polynomial cap for its running
state. It is essential that one iteration be allowed additive growth
only in the size of the context and the item. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

open BudgetRun

def extra (K d M : ℕ) := K*(M+1)^d
def stateCap (K d M : ℕ) := M+M*extra K d M

theorem loop_frame (p : Code (α × β × γ) γ) (K d : ℕ)
    (hi : Increments p.eval K d) (c : α) (xs : List β) (v : γ × ℕ)
    (M cost : ℕ) (hc : width c + width xs ≤ M)
    (h : width v.1 + xs.length*extra K d M ≤ stateCap K d M)
    (ht : ∀ x, width x ≤ M+stateCap K d M → (p.exec x).2 ≤ cost) :
    let a := xs.foldl (advance p.exec c) v
    width a.1 ≤ stateCap K d M ∧ a.2 ≤ v.2+xs.length*(cost+1) := by
  induction xs generalizing v with
  | nil => simpa using h
  | cons x xs ih =>
    rw [cons_width] at hc
    rw [List.length_cons, Nat.succ_mul] at h
    let u := advance p.exec c v x
    have hu : width u.1 ≤ width v.1 + extra K d M := by
      simp only [u,advance,Code.exec_value]
      apply (hi c x v.1).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) d)) _
    have hv : u.2 ≤ v.2+(cost+1) := by
      have hv0 : width v.1 ≤ stateCap K d M := (Nat.le_add_right _ _).trans h
      have hh := ht (c,x,v.1) (by simp only [pair_width]; exact (Nat.add_assoc ..).symm.trans_le (Nat.add_le_add (by omega) hv0))
      simp only [u,advance]; omega
    obtain ⟨hl,hr⟩ := ih u (by omega) (by omega)
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    exact ⟨hl,hr.trans (by omega)⟩

theorem loop_run (p : Code (α × β × γ) γ) (K d : ℕ) (hi : Increments p.eval K d)
    (hp : Runs p.exec) : Runs (Code.loop K d p).exec := by
  obtain ⟨f,hf,hp⟩ := hp
  have he : Poly (stateCap K d) :=
    bound_add bound_first (bound_mul bound_first (bound_mul (bound_const K)
      (bound_pow d (bound_add bound_first (bound_const 1)))))
  let cost (M : ℕ) := f (M+stateCap K d M)
  have hc : Poly cost := bound_comp (f:=f) (g:=fun M _ => M+stateCap K d M) hf (bound_add bound_first he)
  let t (M : ℕ) := M*(cost M+1)
  have ht : Poly t := bound_mul bound_first (bound_add hc (bound_const 1))
  refine ⟨_,finish_poly he ht,?_⟩
  rintro ⟨c,xs,s⟩ M h
  have h' := h
  simp only [pair_width] at h'
  have hl := (length_le xs).trans (show width xs ≤ M by omega)
  obtain ⟨hu,hv⟩ := loop_frame p K d hi c xs (s,0) M (cost M) (by omega)
    (Nat.add_le_add (by dsimp only; omega) (Nat.mul_le_mul_right _ hl))
    (fun x hx => (Nat.le_add_left _ _).trans (hp x _ hx))
  rw [Code.exec]
  exact finish_bound _ _ _ _ _ _ h hu
    (hv.trans ((Nat.zero_add _).trans_le (Nat.mul_le_mul_right _ hl)))

end Grid.FiniteProgram
