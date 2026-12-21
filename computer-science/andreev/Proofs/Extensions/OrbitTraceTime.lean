import ExtensionTime
import OrbitTrace
import NetTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}

theorem ExtensionTime.trace (h : ExtensionTime x f k q)
    {z : ∀ i, K i} (v : ValueTime x k z) :
    ValueTime x k (fun i => (q i).tr (z i)) := by
  refine h.ext.sum (SizeTime.fin h.length) (fun i j => (q i).step j.val (z i)) ?_
  intro J B _ y s j env hj
  simpa only [Extension.step_apply] using (h.pull s env).iter (v.pull s env) hj

theorem ExtensionTime.gamma (h : ExtensionTime x f k q) :
    ∃ γ : ∀ i, K i, ValueTime x k γ ∧ ∀ i, (q i).tr (γ i) = 1 := by
  have test : TestTime x k (fun i z => (q i).tr z = 1) := by
    refine TestTime.build _ h.ext.size ?_
    intro J B _ y s z env hz
    have localTime := h.pull s env
    exact (localTime.trace hz).eq localTime.ext.one
  have witness (i : I) := (q i).tr_one
  exact ⟨_, test.first h.ext.size witness, fun i => (k i).first_spec _ (witness i)⟩

theorem ExtensionTime.beta (h : ExtensionTime x f k q) :
    ∃ β : ∀ i, K i, ValueTime x k β ∧ ∀ i, (q i).σ (β i) ≠ β i := by
  have test : TestTime x k (fun i z => (q i).σ z ≠ z) := by
    refine TestTime.build _ h.ext.size ?_
    intro J B _ y s z env hz
    exact ((h.pull s env).conj hz |>.eq hz).truthNot
  have witness (i : I) : ∃ z, (q i).σ z ≠ z := by
    by_contra absent
    push_neg at absent
    have onto : Function.Surjective (algebraMap (F i) (K i)) :=
      fun z => (q i).fixed.mp (absent z)
    have size := Fintype.card_le_of_surjective _ onto
    have strict : Fintype.card (F i) < Fintype.card (K i) := by
      rw [(q i).card]
      calc
        Fintype.card (F i) = Fintype.card (F i) ^ 1 := (pow_one _).symm
        _ < Fintype.card (F i) ^ r i :=
          Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F i))
            (Nat.lt_of_succ_le (q i).length)
    exact (not_lt_of_ge size) strict
  exact ⟨_, test.first h.ext.size witness, fun i => (k i).first_spec _ (witness i)⟩

#print axioms Andreev.Bit.ExtensionTime.trace
#print axioms Andreev.Bit.ExtensionTime.gamma
#print axioms Andreev.Bit.ExtensionTime.beta

end Andreev.Bit
