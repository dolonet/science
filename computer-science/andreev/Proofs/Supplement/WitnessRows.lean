import ActiveBits
import LiteralSigns

namespace Andreev.Modular

open Andreev.Network Andreev.Projection

variable {K : Type} [Field K] {n m k : ℕ} {A : (Fin n → Bool) → Prop}

def Extends (h : m ≤ n) (z : Fin m → Bool) (x : Fin n → Bool) :=
  ∀ i, x (Fin.castLE h i) = z i

theorem witness_read (t : ReadableTable K k A) (h : m ≤ n) (z : Fin m → Bool)
    (f : BoundedPolynomial K k) :
    Holds (fun u => hide h (literal t u)) z f ↔
      ∃ hf : ∀ x, t.matrix x (f.val.eval x) = true, Extends h z (t.equiv ⟨f,hf⟩).val := by
  simp only [Holds, hide_look, literal_read]
  apply exists_congr
  intro hf
  constructor
  · intro hv i
    have hh := hv (Fin.castLE h i)
    simp only [Fin.coe_castLE,dif_pos i.isLt,Fin.eta,decide_eq_true_eq] at hh
    exact hh.symm
  · intro hv i
    split
    · rename_i hi
      exact decide_eq_true (hv ⟨i.val,hi⟩).symm
    · rfl

/-- Keeping the first m bits as input and hiding the others preserves
one graph per accepting extension of the input. -/
noncomputable def witness_equiv (t : ReadableTable K k A) (h : m ≤ n) (z : Fin m → Bool) :
    {f : BoundedPolynomial K k // Holds (fun u => hide h (literal t u)) z f} ≃
      {x // A x ∧ Extends h z x} :=
  let p := fun f : BoundedPolynomial K k => ∀ x, t.matrix x (f.val.eval x) = true
  let q := fun f : Subtype p => Extends h z (t.equiv f).val
  (Equiv.subtypeEquivRight (witness_read t h z)).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeExists p q).symm.trans <|
      (Equiv.subtypeEquiv t.equiv (q := fun x => Extends h z x.val) (fun _ => Iff.rfl)).trans <|
        Equiv.subtypeSubtypeEquivSubtypeInter A (Extends h z)

theorem witness_exists (t : ReadableTable K k A) (h : m ≤ n) (z : Fin m → Bool) :
    ExistsGraph K k (fun u => look z (hide h (literal t u))) ↔
      ∃ x, A x ∧ Extends h z x := by
  exact nonempty_subtype.symm.trans ((witness_equiv t h z).nonempty_congr.trans nonempty_subtype)

#print axioms witness_read
#print axioms witness_exists

end Andreev.Modular
