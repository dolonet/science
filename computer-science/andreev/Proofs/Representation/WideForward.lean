import WideStorage

namespace Andreev.Bit

open Polynomial Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} {p : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Field (K i)]
  [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Fintype (T i)] {y : ∀ i, T i → K i}
  {u : I → ℕ} {ℓ : ∀ i, K i →ₗ[ZMod (p i)] (Fin (u i) → ZMod (p i))}
  {U : ∀ i, Submodule (ZMod (p i)) (T i → Fin (u i) → ZMod (p i))}
  {b : ∀ i, WideData (y i) (ℓ i) (U i)} {d : ∀ i, WideStored (b i)}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}

/-- Evaluate the actual solution obtained by clearing denominators.
The product of the selected cubics never vanishes at a field element. -/
theorem WideStoredTime.forward (h : WideStoredTime x z d) (field : FieldTime x z)
    (prime : FieldTime x f) (base : WordTime x (fun i => marks (p i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (count : WordTime x (fun i => marks (b i).n))
    {a : ∀ i, Fin (b i).n → ZMod (p i)}
    (digits : MapTime x (fun i => Numbering.fin (b i).n) f a)
    (P : ∀ i, Polynomial (K i))
    (eq : ∀ i, (d i).M * P i = delta (p i) (d i).C (store (d i).B (a i))) :
    MapTime x z z (fun i r => (P i).eval r) := by
  have values : MapTime x z z (fun i r => (store (d i).B (a i)).eval r) := by
    simp only [store, eval_finset_sum, eval_mul, eval_C]
    refine MapTime.build _ field.size field.size ?_
    intro J G _ w s r env hr
    have ops := field.pull s env
    refine ops.sumFin (env.trans (count.reindex s)) _ ?_
    intro L H _ v t j old hj
    have input := old.trans (env.reindex t)
    have fld := field.pull (s ∘ t) input
    have sz := prime.size.pull (s ∘ t) input
    have c := (digits.pull (s ∘ t) input).apply sz hj
    exact fld.mul ((emb.pull (s ∘ t) input).apply fld.size c)
      ((h.basis.pull (s ∘ t) input).apply fld.size fld.size hj (hr.pull t old))
  refine MapTime.build _ field.size field.size ?_
  intro J G _ w s r env hr
  have ops := field.pull s env
  have val := (values.pull s env).apply ops.size hr
  have curve := (h.curve.pull s env).apply ops.size hr
  have prod := (h.product.pull s env).apply ops.size hr
  have pow := env.trans (base.reindex s)
  have rhs := ops.sub (ops.pow val pow)
    (ops.mul (ops.pow curve (pow.sub (WordTime.fixed w (marks 1)))) val)
  refine (ops.div rhs prod).congr (fun _ => rfl) ?_
  intro j
  have evalEq := congrArg (eval (r j)) (eq (s j))
  simp only [delta, eval_mul, eval_sub, eval_pow] at evalEq
  dsimp only
  rw [← evalEq, mul_div_cancel_left₀ _ ((d (s j)).regular (r j))]

#print axioms WideStoredTime.forward

end Andreev.Bit
