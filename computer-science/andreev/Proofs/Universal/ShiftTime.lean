import QuadraticTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}

theorem QuadraticTime.shift (h : QuadraticTime x f k q) :
    ∃ a : ∀ i, K i, ValueTime x k a ∧
      ∀ i, a i ≠ 0 ∧ (q i).σ (a i) ≠ a i ∧ a i + (q i).σ (a i) ≠ 0 := by
  let good (i : I) (a : K i) := a ≠ 0 ∧ (q i).σ a ≠ a ∧ a + (q i).σ a ≠ 0
  have existsGood (i : I) : ∃ a, good i a := by
    obtain ⟨b, hb⟩ := (q i).exists_nonfixed
    obtain ⟨a, _, ha⟩ := (q i).good_shift hb
    exact ⟨a, ha⟩
  have test : TestTime x k good := by
    refine TestTime.build good h.ext.size ?_
    intro J B _ y s a env ha
    have localTime := h.pull s env
    have conj := localTime.conj ha
    have zero := localTime.ext.zero
    have trace := localTime.ext.add ha conj
    exact (ha.eq zero).truthNot.truthAnd
      ((conj.eq ha).truthNot.truthAnd (trace.eq zero).truthNot)
  exact ⟨fun i => (k i).first (good i) (existsGood i),
    test.first h.ext.size existsGood, fun i => (k i).first_spec (good i) (existsGood i)⟩

#print axioms Andreev.Bit.QuadraticTime.shift

end Andreev.Bit
