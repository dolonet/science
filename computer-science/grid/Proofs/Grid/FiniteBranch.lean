import Grid.FiniteCost

/-! Running the selected branch. The unused branch does not execute. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

open BudgetRun

theorem choose_run (p : α → Bool × ℕ) (q r : α → β × ℕ)
    (hp : Runs p) (hq : Runs q) (hr : Runs r) :
    Runs (fun x =>
      let u := p x
      let v := if u.1 then q x else r x
      finish x v.1 (u.2+v.2)) := by
  obtain ⟨f,hf,hp⟩ := hp
  obtain ⟨g,hg,hq⟩ := hq
  obtain ⟨k,hk,hr⟩ := hr
  let t (M : ℕ) := f M+g M+k M
  have ht : Poly t := bound_add (bound_add hf hg) hk
  refine ⟨_,finish_poly ht ht,fun x M hx => ?_⟩
  have h := hp x M hx
  have hq' := hq x M hx
  have hr' := hr x M hx
  dsimp only
  split <;> apply finish_bound _ _ _ _ _ _ hx <;> simp only [t] <;> omega

theorem option_run (p : α × β → γ × ℕ) (q : α → γ × ℕ)
    (hp : Runs p) (hq : Runs q) :
    Runs (fun x : α × Option β =>
      let u := match x.2 with | none => q x.1 | some y => p (x.1,y)
      finish x u.1 u.2) := by
  obtain ⟨f,hf,hp⟩ := hp
  obtain ⟨g,hg,hq⟩ := hq
  let t (M : ℕ) := f M+g M
  have ht : Poly t := bound_add hf hg
  refine ⟨_,finish_poly ht ht,?_⟩
  rintro ⟨x,_|y⟩ M hx
  · have h := hq x M (by rw [pair_width] at hx; omega)
    dsimp only
    apply finish_bound _ _ _ _ _ _ hx <;> simp only [t] <;> omega
  · have h := hp (x,y) M (by rw [pair_width,some_width] at hx; rw [pair_width]; omega)
    dsimp only
    apply finish_bound _ _ _ _ _ _ hx <;> simp only [t] <;> omega

end Grid.FiniteProgram
