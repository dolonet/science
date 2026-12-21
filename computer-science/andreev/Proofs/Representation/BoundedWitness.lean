import MatrixVerifier
import Mathlib.Data.List.OfFn

namespace Andreev.Bit

def padWitness (n : ℕ) (w : List Bool) : List Bool :=
  List.replicate (n - w.length) true ++ false :: w

theorem padWitness_length {n : ℕ} {w : List Bool} (h : w.length ≤ n) :
    (padWitness n w).length = n + 1 := by
  simp only [padWitness, List.length_append, List.length_replicate, List.length_cons]
  rw [Nat.add_succ, Nat.sub_add_cancel h]

private theorem eq_of_padded_eq {v w : List Bool} {a b : ℕ}
    (h : List.replicate a true ++ false :: v = List.replicate b true ++ false :: w) :
    v = w := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact (List.cons.inj h).2
    | succ b => simp at h
  | succ a ih =>
    cases b with
    | zero => simp at h
    | succ b => exact ih (by simpa using h)

theorem padWitness_injective (n : ℕ) : Function.Injective (padWitness n) :=
  fun _ _ h => eq_of_padded_eq h

private def witnessBits {n : ℕ} {w : List Bool} (h : w.length ≤ n) :
    Fin (n + 1) → Bool :=
  fun i => (padWitness n w).get (Fin.cast (padWitness_length h).symm i)

private theorem ofFn_witnessBits {n : ℕ} {w : List Bool} (h : w.length ≤ n) :
    List.ofFn (witnessBits h) = padWitness n w := by
  have hc := List.ofFn_congr (padWitness_length h) (padWitness n w).get
  rw [List.ofFn_get] at hc
  exact hc.symm

noncomputable def boundedWitness_equiv (n : ℕ) (P : List Bool → Prop)
    (h : ∀ w, P w → w.length ≤ n) :
    {w // P w} ≃ {b : Fin (n + 1) → Bool // ∃ w, P w ∧ padWitness n w = List.ofFn b} := by
  let encode (w : {w // P w}) := witnessBits (h w.1 w.2)
  let f (w : {w // P w}) :
      {b : Fin (n + 1) → Bool // ∃ w, P w ∧ padWitness n w = List.ofFn b} :=
    ⟨encode w, ⟨w.1, w.2, (ofFn_witnessBits (h w.1 w.2)).symm⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro v w heq
    have hb : encode v = encode w := congrArg Subtype.val heq
    apply Subtype.ext
    apply padWitness_injective n
    simpa only [encode, ofFn_witnessBits] using congrArg List.ofFn hb
  · intro ⟨b, w, hw, hb⟩
    refine ⟨⟨w, hw⟩, Subtype.ext (List.ofFn_injective ?_)⟩
    simpa only [f, encode, ofFn_witnessBits] using hb

theorem boundedWitness_finite (n : ℕ) (P : List Bool → Prop)
    (h : ∀ w, P w → w.length ≤ n) : Finite {w // P w} :=
  Finite.of_injective _ (boundedWitness_equiv n P h).injective

#print axioms padWitness_length
#print axioms padWitness_injective
#print axioms boundedWitness_equiv
#print axioms boundedWitness_finite

end Andreev.Bit
