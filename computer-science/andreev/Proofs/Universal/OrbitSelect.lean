import OrbitBasis
import OrbitTests
import OrbitCoefficients

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}

theorem ExtensionTime.select (h : ExtensionTime x f k q)
    (sz : SizeTime x v) (site : MapTime x v k (fun i => (a i).x)) :
    ∃ b : ∀ i, OrbitBasis (a i),
      MapTime x (fun i => (v i).prod (v i)) k (fun i => (b i).w) := by
  let row (i : I) := (v i).prod (v i)
  let col (i : I) := (k i).subtype (q i).Full
  let den (i : I) (z : {w : K i // (q i).Full w}) := (q i).key z.val
  letI : ∀ i, Fintype {w : K i // (q i).Full w} := fun i =>
    Fintype.ofEquiv _ (col i).elem
  have rows := sz.prod sz
  have cols := h.full.sizeSubtype h.ext.size
  have matrix := (h.columns (a := a) sz site).restrictCols rows h.ext.size h.ext.size h.full
  obtain ⟨n,ix,_,time,keys,ind,_,count⟩ :=
    matrix.distinctColumns (den := den) (U := fun _ => ⊤) rows cols h.ext
      (h.same.restrictPair h.ext.size h.full) (fun i => (a i).span) (fun i => (a i).remains)
  have length (i : I) : (row i).size = n i := by
    rw [count, site_dimension, ← Fintype.card_congr (v i).elem, Fintype.card_fin, pow_two]
    rfl
  let e (i : I) := (row i).elem.symm.trans (finCongr (length i))
  let b (i : I) : OrbitBasis (a i) :=
    ⟨fun j => (ix i (e i j)).val, fun j => (ix i (e i j)).property,
      (keys i).comp (e i).injective, (ind i).comp (e i) (e i).injective⟩
  refine ⟨b, MapTime.build _ rows h.ext.size ?_⟩
  intro J B _ y s j env hj
  have arg : ValueTime y (fun l => Numbering.fin (n (s l))) (fun l => e (s l) (j l)) := hj
  exact (h.full.pull s env).subtypeVal (h.ext.size.pull s env)
    ((time.pull s env).apply (cols.pull s env) arg)

#print axioms ExtensionTime.select

end Andreev.Bit
