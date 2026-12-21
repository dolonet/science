import FieldArithmetic
import FilterTime

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} {x : I → List A}
  {R C D K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {g : ∀ i, Numbering (D i)} {k : ∀ i, Numbering (K i)}
  {M : ∀ i, Matrix (R i) (C i) (K i)}

/-- The full rectangular array in row-major order. -/
def MatrixTime (x : I → List A) (e : ∀ i, Numbering (R i)) (f : ∀ i, Numbering (C i))
    (k : ∀ i, Numbering (K i)) (M : ∀ i, Matrix (R i) (C i) (K i)) : Prop :=
  MapTime x (fun i => (e i).prod (f i)) k (fun i z => M i z.1 z.2)

variable [Fintype A]

theorem MatrixTime.pull {J : Type*} {B : Type} {y : J → List B} (h : MatrixTime x e f k M)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    MatrixTime y (fun j => e (s j)) (fun j => f (s j)) (fun j => k (s j))
      (fun j => M (s j)) :=
  MapTime.pull h s env

theorem MatrixTime.build (M : ∀ i, Matrix (R i) (C i) (K i))
    (rows : SizeTime x e) (cols : SizeTime x f) (sz : SizeTime x k)
    (entry : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (r : ∀ j, R (s j)) (c : ∀ j, C (s j)),
      WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) r → ValueTime y (fun j => f (s j)) c →
      ValueTime y (fun j => k (s j)) (fun j => M (s j) (r j) (c j))) :
    MatrixTime x e f k M := by
  refine MapTime.build _ (rows.prod cols) sz ?_
  intro J B _ y s z env arg
  have width := cols.pull s env
  exact entry J s (fun j => (z j).1) (fun j => (z j).2) env (arg.fst width) (arg.snd width)

theorem MatrixTime.apply (h : MatrixTime x e f k M) (cols : SizeTime x f) (sz : SizeTime x k)
    {r : ∀ i, R i} {c : ∀ i, C i} (hr : ValueTime x e r) (hc : ValueTime x f c) :
    ValueTime x k (fun i => M i (r i) (c i)) :=
  MapTime.apply (e := fun i => (e i).prod (f i)) (g := fun i z => M i z.1 z.2)
    h sz (hr.pair hc cols)

theorem MatrixTime.row (h : MatrixTime x e f k M) (cols : SizeTime x f) (sz : SizeTime x k)
    {r : ∀ i, R i} (hr : ValueTime x e r) :
    MapTime x f k (fun i => M i (r i)) := by
  refine MapTime.build _ cols sz ?_
  intro J B _ y s c env hc
  exact (h.pull s env).apply (cols.pull s env) (sz.pull s env) (hr.pull s env) hc

theorem MatrixTime.col (h : MatrixTime x e f k M) (rows : SizeTime x e) (cols : SizeTime x f)
    (sz : SizeTime x k) {c : ∀ i, C i} (hc : ValueTime x f c) :
    MapTime x e k (fun i r => M i r (c i)) := by
  refine MapTime.build _ rows sz ?_
  intro J B _ y s r env hr
  exact (h.pull s env).apply (cols.pull s env) (sz.pull s env) hr (hc.pull s env)

theorem MatrixTime.transpose (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (sz : SizeTime x k) :
    MatrixTime x f e k (fun i => (M i)ᵀ) := by
  refine MatrixTime.build _ cols rows sz ?_
  intro J B _ y s c r env hc hr
  exact (h.pull s env).apply (cols.pull s env) (sz.pull s env) hr hc

variable [∀ i, Field (K i)] [∀ i, Fintype (C i)]

theorem MatrixTime.mulVec (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, C i → K i} (hb : MapTime x f k b) :
    MapTime x e k (fun i => M i *ᵥ b i) := by
  refine MapTime.build _ rows field.size ?_
  intro J B _ y s r env hr
  have t := field.pull s env
  have width := cols.pull s env
  exact t.dot width ((h.pull s env).row width t.size hr) (hb.pull s env)

theorem MatrixTime.mul (h : MatrixTime x e f k M)
    {N : ∀ i, Matrix (C i) (D i) (K i)} (hn : MatrixTime x f g k N)
    (rows : SizeTime x e) (mid : SizeTime x f) (cols : SizeTime x g) (field : FieldTime x k) :
    MatrixTime x e g k (fun i => M i * N i) := by
  refine MatrixTime.build _ rows cols field.size ?_
  intro J B _ y s r c env hr hc
  have t := field.pull s env
  have width := mid.pull s env
  exact t.dot width ((h.pull s env).row width t.size hr)
    ((hn.pull s env).col width (cols.pull s env) t.size hc)

#print axioms MatrixTime
#print axioms MatrixTime.pull
#print axioms MatrixTime.build
#print axioms MatrixTime.apply
#print axioms MatrixTime.row
#print axioms MatrixTime.col
#print axioms MatrixTime.transpose
#print axioms MatrixTime.mulVec
#print axioms MatrixTime.mul

end Andreev.Bit
