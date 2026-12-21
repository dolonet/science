import CubicPool
import CubicTime
import CharTime
import SelectColumns

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E T C : I → Type} [∀ i, Field (E i)] {z : ∀ i, Numbering (E i)}
  {a b : ∀ i, E i} {t : ∀ i, Numbering (T i)} {c : ∀ i, Numbering (C i)}
  {P : ∀ i, C i → Polynomial (E i)} {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}

/-- Evaluate every irreducible cubic on both sides at every element of the field. -/
theorem FieldTime.poolTime (h : FieldTime x z) (ha : ValueTime x z a)
    (hb : ValueTime x z b) :
    SizeTime x (fun i => poolNum (z i) (a i) (b i)) ∧
    MatrixTime x (fun i => poolNum (z i) (a i) (b i)) z z
      (fun i j u => (cubicPool (a i) (b i) j).eval u) := by
  have l := h.cubicIrred ha
  have r := h.cubicIrred hb
  have size := (l.sizeSubtype h.size).sum (r.sizeSubtype h.size)
  refine ⟨size,MatrixTime.build _ size h.size h.size ?_⟩
  intro J B _ w s j u env hj hu
  have f := h.pull s env
  let val (k : J) (p : Pool (a (s k)) (b (s k))) :=
    (cubicPool (a (s k)) (b (s k)) p).eval (u k)
  have read : MapTime w (fun k => poolNum (z (s k)) (a (s k)) (b (s k)))
      (fun k => z (s k)) val := by
    have left := l.pull s env
    have right := r.pull s env
    have ls := left.sizeSubtype f.size
    have rs := right.sizeSubtype f.size
    refine MapTime.sumDom ls rs f.size ?_ ?_
    · refine MapTime.build _ ls f.size ?_
      intro J' B' _ w' s' p src arg
      have g := f.pull s' src
      exact g.evalCubic ((ha.pull s env).pull s' src)
        ((left.pull s' src).subtypeVal g.size arg) (hu.pull s' src)
    · refine MapTime.build _ rs f.size ?_
      intro J' B' _ w' s' p src arg
      have g := f.pull s' src
      exact g.evalCubic ((hb.pull s env).pull s' src)
        ((right.pull s' src).subtypeVal g.size arg) (hu.pull s' src)
  exact read.apply f.size hj

theorem CharTime.normalColumns (h : CharTime x z χ) (field : FieldTime x z)
    (rows : SizeTime x t) (cols : SizeTime x c)
    (values : MatrixTime x c z z (fun i j u => (P i j).eval u))
    (addr : MapTime x t z y) (anchor : ValueTime x t e) :
    MatrixTime x t c (fun _ => colorNum)
      (fun i r j => normCol (e i) (rawColumn (P i) (χ i) (y i) j) r) := by
  have pivot := addr.apply field.size anchor
  refine MatrixTime.build _ rows cols colorTimeField.size ?_
  intro J B _ w s r j env hr hj
  have f := field.pull s env
  have table := values.pull s env
  have char := h.pull s env
  have row := (addr.pull s env).apply f.size hr
  exact colorTimeField.sub (char.apply (table.apply f.size f.size hj row))
    (char.apply (table.apply f.size f.size hj (pivot.pull s env)))

#print axioms FieldTime.poolTime
#print axioms CharTime.normalColumns

end Andreev.Bit
