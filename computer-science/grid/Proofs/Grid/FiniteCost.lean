import Grid.FiniteMeasure

/-! Composition of execution bounds. The allowance is uniform over
all values of at most the specified size. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

open BudgetRun

abbrev Poly (f : ℕ → ℕ) := HasBound (fun n _ => f n)
def Runs (r : α → β × ℕ) :=
  ∃ f : ℕ → ℕ, Poly f ∧ ∀ x M, width x ≤ M → width (r x).1 + (r x).2 ≤ f M

theorem finish_poly {u v : ℕ → ℕ} (a : Poly u) (b : Poly v) :
    Poly (fun M => u M+v M+rate (M+u M)) :=
  bound_add (bound_add a b)
    (bound_pow 3 (bound_add (bound_add bound_first a) (bound_const 1)))

theorem finish_bound (x : α) (y : β) (z M u v : ℕ)
    (hx : width x ≤ M) (hy : width y ≤ u) (hz : z ≤ v) :
    width (finish x y z).1 + (finish x y z).2 ≤ u+v+rate (M+u) := by
  simp only [finish,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add hy hz) (Nat.pow_le_pow_left (by omega) _)

theorem primitive (f : α → β) (k : ℕ) (h : ∀ x, width (f x) ≤ 2*width x+k) :
    Runs (fun x => finish x (f x) 0) := by
  refine ⟨_,finish_poly (u:=fun M => 2*M+k) (v:=fun _ => 0)
    (bound_add (bound_mul (bound_const 2) bound_first) (bound_const k)) (bound_const 0),?_⟩
  exact fun x M hx => finish_bound x _ 0 M _ 0 hx ((h x).trans (by dsimp only; omega)) le_rfl

theorem pairing (p : α → β × ℕ) (q : α → γ × ℕ) (hp : Runs p) (hq : Runs q) :
    Runs (fun x => finish x ((p x).1,(q x).1) ((p x).2+(q x).2)) := by
  obtain ⟨f,hf,hp⟩ := hp
  obtain ⟨g,hg,hq⟩ := hq
  let t (M : ℕ) := f M+g M
  have ht : Poly t := bound_add hf hg
  refine ⟨_,finish_poly ht ht,fun x M hx => ?_⟩
  have h := hp x M hx
  have h' := hq x M hx
  apply finish_bound _ _ _ _ _ _ hx <;> simp only [pair_width,t] <;> omega

theorem sequence (p : α → β × ℕ) (q : β → γ × ℕ) (hp : Runs p) (hq : Runs q) :
    Runs (fun x => finish x (q (p x).1).1 ((p x).2+(q (p x).1).2)) := by
  obtain ⟨f,hf,hp⟩ := hp
  obtain ⟨g,hg,hq⟩ := hq
  have ht : Poly (fun M => g (f M)) := bound_comp hg hf
  refine ⟨_,finish_poly ht (v:=fun M => f M+g (f M)) (bound_add hf ht),fun x M hx => ?_⟩
  have h := hp x M hx
  have h' := hq (p x).1 (f M) (by omega)
  apply finish_bound _ _ _ _ _ _ hx <;> (try dsimp only) <;> omega

end Grid.FiniteProgram
