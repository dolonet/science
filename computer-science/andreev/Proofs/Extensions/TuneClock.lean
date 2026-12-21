import OrbitTraceTime
import OrbitRule

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}

structure TuneClock (x : I → List A) (f : ∀ i, Numbering (F i))
    (k : ∀ i, Numbering (K i)) (t : ∀ i, Tune (q i)) : Prop where
  field : ExtensionTime x f k q
  beta : ValueTime x k (fun i => (t i).β)
  gamma : ValueTime x k (fun i => (t i).γ)
  unit : ValueTime x k (fun i => (t i).u)

variable [Fintype A] {t : ∀ i, Tune (q i)} (h : TuneClock x f k t)

theorem TuneClock.pull {y : J → List B} (s : J → I)
    (env : WordTime y (fun j => x (s j))) :
    TuneClock y (fun j => f (s j)) (fun j => k (s j)) (fun j => t (s j)) :=
  ⟨h.field.pull s env, h.beta.pull s env, h.gamma.pull s env, h.unit.pull s env⟩

private theorem TuneClock.delta :
    ValueTime x k (fun i => (t i).delta) :=
  h.field.ext.sub h.beta (h.field.conj h.beta)

theorem TuneClock.coef {l : ∀ i, K i} (hl : ValueTime x k l) :
    ValueTime x k (fun i => (t i).coef (l i)) :=
  h.field.ext.add h.gamma (h.field.ext.mul hl h.delta)

theorem TuneClock.read {l y : ∀ i, K i} (hl : ValueTime x k l) (hy : ValueTime x k y) :
    ValueTime x k (fun i => (t i).read (l i) (y i)) := by
  have ext := h.field.ext
  have arg := ext.div (ext.mul (h.coef hl) (ext.mul h.delta hy)) h.unit
  exact ext.sub (ext.mul h.unit (h.field.trace arg)) (ext.mul h.beta hy)

theorem TuneClock.line {y : ∀ i, K i} (hy : ValueTime x k y) :
    WordTime x (fun i => [truthBit ((t i).line (y i))]) := by
  have ratio := h.field.ext.div hy h.unit
  exact (h.field.conj ratio).eq ratio

theorem TuneClock.test {l y : ∀ i, K i} (hl : ValueTime x k l) (hy : ValueTime x k y) :
    WordTime x (fun i => [truthBit ((t i).test (l i) (y i))]) := by
  have ext := h.field.ext
  have arg := ext.div (ext.mul (h.coef hl) (h.field.conj hy)) h.unit
  exact (h.field.trace arg).eq ext.zero

#print axioms Andreev.Bit.TuneClock
#print axioms Andreev.Bit.TuneClock.pull
#print axioms Andreev.Bit.TuneClock.coef
#print axioms Andreev.Bit.TuneClock.read
#print axioms Andreev.Bit.TuneClock.line
#print axioms Andreev.Bit.TuneClock.test

end Andreev.Bit
