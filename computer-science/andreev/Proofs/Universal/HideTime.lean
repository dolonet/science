import RowTime
import HideRows

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} {x : I → List A}
  {F K X H Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {a : ∀ i, Numbering (H i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (X i ⊕ H i) (Y i) (D i) (R i ⊕ H i) (T i)}

private theorem rank_sumAssoc_symm {V W Z : Type}
    (v : Numbering V) (w : Numbering W) (z : Numbering Z) (p : V ⊕ (W ⊕ Z)) :
    (((v.sum w).sum z).rank ((Equiv.sumAssoc V W Z).symm p)).val =
      ((v.sum (w.sum z)).rank p).val := by
  rcases p with p | (p | p) <;> simp
  exact Nat.add_assoc _ _ _

/-- Moving a site to the auxiliary rows preserves polynomial-time table construction. -/
theorem RowTime.hide (h : RowTime x (fun i => (e i).sum (a i)) z f k S)
    (xs : SizeTime x e) (hs : SizeTime x a) (field : FieldTime x f) (ks : SizeTime x k)
    (part : ∀ i, D i ⊕ R i ≃ X i) :
    RowTime x e (fun i => (a i).sum (z i)) f k (fun i => hideRows (S i) (part i)) := by
  have alphabet : Nonempty (Fintype A) := by
    obtain ⟨m, hm, input, _, _, _⟩ := xs
    letI := hm m.k₀
    exact ⟨Fintype.ofEquiv _ input.symm⟩
  let ⟨finiteAlphabet⟩ := alphabet
  letI : Fintype A := finiteAlphabet
  refine ⟨xs, hs.sum h.ys, ?_, ?_, ?_⟩
  · refine MapTime.build _ (xs.sum (hs.sum h.ys)) ks ?_
    intro J B _ y s p env hp
    apply (h.address.pull s env).apply (ks.pull s env)
    exact hp.congr (fun _ => rfl) (fun j => congrArg marks
      (rank_sumAssoc_symm (e (s j)) (a (s j)) (z (s j)) (p j)).symm)
  · refine MatrixTime.build _ xs ks (field.size.prod field.size) ?_
    intro J B _ y s r c env hr hc
    exact (h.readings.pull s env).apply (ks.pull s env)
      ((field.size.prod field.size).pull s env) hr.inl hc
  · refine MatrixTime.build _ (hs.sum h.ys) ks field.size ?_
    intro J B _ y s r c env hr hc
    refine ValueTime.sumCases (hs.pull s env) hr ?_ ?_
    · intro hidden
      let left (j : (t : J) × {b : H (s t) // r t = Sum.inl b}) := j.1
      have env' := env.reindex left
      have ks' := ks.pull (s ∘ left) env'
      have field' := field.pull (s ∘ left) env'
      have readings := (h.readings.pull (s ∘ left) env').apply ks'
        (field'.size.prod field'.size) (hidden.inr (xs.pull (s ∘ left) env')) (hc.reindex left)
      refine (field'.sub (readings.fst field'.size) (readings.snd field'.size)).congr
        (fun _ => rfl) ?_
      intro j
      exact congrArg (fun row =>
        marks ((f (s j.1)).rank ((hideRows (S (s j.1)) (part (s j.1))).auxiliary row (c j.1))).val)
        j.2.property.symm
    · intro auxiliary
      let right (j : (t : J) × {b : Y (s t) // r t = Sum.inr b}) := j.1
      have env' := env.reindex right
      have timed := (h.auxiliary.pull (s ∘ right) env').apply (ks.pull (s ∘ right) env')
        (field.size.pull (s ∘ right) env') auxiliary (hc.reindex right)
      refine timed.congr (fun _ => rfl) ?_
      intro j
      exact congrArg (fun row =>
        marks ((f (s j.1)).rank ((hideRows (S (s j.1)) (part (s j.1))).auxiliary row (c j.1))).val)
        j.2.property.symm

end Andreev.Bit

#print axioms Andreev.Bit.RowTime.hide
