import CharData

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} {z : ∀ i, Numbering (E i)} {a b : ∀ i, E i}

theorem ValueTime.iteProp {P : I → Prop} [∀ i, Decidable (P i)]
    (test : WordTime x (fun i => [truthBit (P i)])) (ha : ValueTime x z a)
    (hb : ValueTime x z b) : ValueTime x z (fun i => if P i then a i else b i) := by
  refine (ValueTime.cond test ha hb).congr (fun _ => rfl) ?_
  intro i
  simp only [truthBit_iff]

variable [∀ i, Field (E i)]

theorem FieldTime.isCube (field : FieldTime x z) (v : ValueTime x z a) :
    WordTime x (fun i => [truthBit (Cube (a i))]) := by
  have t : TestTime x z (fun i y => a i = y ^ 3) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s y env hy
    exact (v.pull s env).eq ((field.pull s env).pow hy (WordTime.fixed w (marks 3)))
  exact t.any field.size

theorem FieldTime.firstNoncube (field : FieldTime x z) (existsOne : ∀ i, ∃ a : E i, ¬Cube a) :
    ∃ v : ∀ i, E i, ValueTime x z v ∧ ∀ i, ¬Cube (v i) := by
  have t : TestTime x z (fun _ y => ¬Cube y) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s y env hy
    exact ((field.pull s env).isCube hy).truthNot
  exact ⟨_,t.first field.size existsOne,fun i => (z i).first_spec _ (existsOne i)⟩

#print axioms ValueTime.iteProp
#print axioms FieldTime.isCube
#print axioms FieldTime.firstNoncube

end Andreev.Bit
