import InverseNumber
import SumNumber

namespace Andreev.Bit

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}

structure FieldTime (x : I → List A) (e : ∀ i, Numbering (K i)) : Prop where
  size : SizeTime x e
  plus : MapTime x (fun i => (e i).prod (e i)) e (fun _ z => z.1 + z.2)
  times : MapTime x (fun i => (e i).prod (e i)) e (fun _ z => z.1 * z.2)

variable [Fintype A] {a b : ∀ i, K i}

theorem FieldTime.pull (h : FieldTime x e) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    FieldTime y (fun j => e (s j)) :=
  ⟨h.size.pull s env,h.plus.pull s env,h.times.pull s env⟩

theorem FieldTime.add (h : FieldTime x e) (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x e (fun i => a i + b i) :=
  h.plus.apply h.size (ha.pair hb h.size)

theorem FieldTime.mul (h : FieldTime x e) (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x e (fun i => a i * b i) :=
  h.times.apply h.size (ha.pair hb h.size)

#print axioms FieldTime
#print axioms FieldTime.pull
#print axioms FieldTime.add
#print axioms FieldTime.mul

end Andreev.Bit
