import MachinePipe

namespace Andreev.Bit

open Turing Polynomial

theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | h_monomial n c =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

variable {I J : Type*} {A B D : Type}

/-- The index specifies the promised input/output pairs. Only the input
word is supplied to the machine. The two alphabet bijections, machine and
polynomial are fixed for the entire family. Output is stacked in reverse. -/
def WordTime (x : I → List A) (y : I → List B) : Prop :=
  ∃ (m : FinTM2) (_ : ∀ k, Fintype (m.Γ k))
    (i : A ≃ m.Γ m.k₀) (o : B ≃ m.Γ m.k₁) (p : Polynomial ℕ),
      ∀ t, (y t).length ≤ p.eval (x t).length ∧
        Nonempty (TM2OutputsInTime m ((x t).map i)
          (some ((y t).reverse.map o)) (p.eval (x t).length))

variable {x : I → List A} {y : I → List B} {z : I → List D}

theorem WordTime.reindex (h : WordTime x y) (f : J → I) :
    WordTime (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨m, hm, i, o, p, ht⟩ := h
  exact ⟨m, hm, i, o, p, fun j => ht (f j)⟩

theorem WordTime.congr (h : WordTime x y) {x' : I → List A} {y' : I → List B}
    (hx : ∀ t, x t = x' t) (hy : ∀ t, y t = y' t) : WordTime x' y' :=
  (funext hx : x = x') ▸ (funext hy : y = y') ▸ h

theorem WordTime.trans (h : WordTime x y) (g : WordTime y z) : WordTime x z := by
  obtain ⟨a, fa, i, j, p, ha⟩ := h
  obtain ⟨b, fb, k, l, q, hb⟩ := g
  letI := fa a.k₁
  let c : a.Γ a.k₁ → b.Γ b.k₀ := k ∘ j.symm
  refine ⟨pipe a b c, pipe_stackFintype a b c fa fb, i, l, p+p+1+q.comp p, ?_⟩
  intro t
  obtain ⟨hy,⟨ra⟩⟩ := ha t
  obtain ⟨hz,⟨rb⟩⟩ := hb t
  have he : (((y t).reverse.map j).reverse.map c) = (y t).map k := by
    rw [List.reverse_map, List.reverse_reverse, List.map_map]
    simp [c, Function.comp_def]
  rw [← he] at rb
  let run := pipe_outputs a b c ra rb
  have hq := poly_eval_mono q hy
  simp only [eval_add, eval_one, eval_comp]
  refine ⟨by omega, ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩⟩
  simp only [List.length_map, List.length_reverse]
  omega

theorem WordTime.size (h : WordTime x y) :
    ∃ p : Polynomial ℕ, ∀ t, (y t).length ≤ p.eval (x t).length := by
  obtain ⟨_,_,_,_,p,r⟩ := h
  exact ⟨p,fun t => (r t).1⟩

#print axioms poly_eval_mono
#print axioms WordTime.reindex
#print axioms WordTime.congr
#print axioms WordTime.trans
#print axioms WordTime.size

end Andreev.Bit
