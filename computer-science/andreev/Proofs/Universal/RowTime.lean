import TraceControlsRows
import QuadraticTime
import FilterTime
import MatrixTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I U : Type*} {A B : Type} {x : I → List A} {y : U → List B}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

/-- Tables for all the local operations. The partition of the sites is
independent of these tables and can be supplied separately. -/
structure RowTime (x : I → List A) (e : ∀ i, Numbering (X i)) (z : ∀ i, Numbering (Y i))
    (f : ∀ i, Numbering (F i)) (k : ∀ i, Numbering (K i))
    (S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)) : Prop where
  xs : SizeTime x e
  ys : SizeTime x z
  address : MapTime x (fun i => (e i).sum (z i)) k (fun i p => ((S i).address p).val)
  readings : MatrixTime x e k (fun i => (f i).prod (f i)) (fun i a b => (S i).readings a b)
  auxiliary : MatrixTime x z k f (fun i a b => (S i).auxiliary a b)

theorem RowTime.pull [Fintype A] (h : RowTime x e z f k S)
    (s : U → I) (env : WordTime y (fun a => x (s a))) :
    RowTime y (fun a => e (s a)) (fun a => z (s a)) (fun a => f (s a)) (fun a => k (s a))
      (fun a => S (s a)) :=
  ⟨h.xs.pull s env,h.ys.pull s env,h.address.pull s env,h.readings.pull s env,h.auxiliary.pull s env⟩

theorem RowTime.sampleAux [Fintype A] (h : RowTime x e z f k S) (ks : SizeTime x k)
    (fs : SizeTime x f) {a : ∀ i, Y i} {b : ∀ i, K i}
    (ha : ValueTime x z a) (hb : ValueTime x k b) :
    ValueTime x f (fun i => (S i).auxiliary (a i) (b i)) :=
  h.auxiliary.apply ks fs ha hb

theorem RowTime.sampleSite [Fintype A] (h : RowTime x e z f k S) (ks : SizeTime x k)
    (fs : SizeTime x f) {a : ∀ i, X i} {b : ∀ i, K i}
    (ha : ValueTime x e a) (hb : ValueTime x k b) :
    ValueTime x (fun i => (f i).prod (f i)) (fun i => (S i).readings (a i) (b i)) :=
  h.readings.apply ks (fs.prod fs) ha hb

#print axioms RowTime
#print axioms RowTime.sampleAux
#print axioms RowTime.sampleSite
#print axioms RowTime.pull

end Andreev.Bit
