import GridInverse
import TableEntries
import SymbolNumber

namespace Andreev.Bit

open Andreev.Network Andreev.Projection

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
  {n k : I → ℕ} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
  {t : ∀ i, ReadableTable (K i) (k i) (acc i)}

abbrev SingleAccept (acc : ∀ i : I, (Fin (n i) → Bool) → Prop) :=
  (i : I) × {v // acc i v}

abbrev SingleFit (t : ∀ i : I, ReadableTable (K i) (k i) (acc i)) :=
  (i : I) × {p : BoundedPolynomial (K i) (k i) //
    ∀ a, (t i).matrix a (p.val.eval a) = true}

/-- Construction and encoding use one and the same table. -/
structure SingleTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (t : ∀ i, ReadableTable (K i) (k i) (acc i)) : Prop where
  output : GridOutputTime x z t
  forward : WordTime
    (fun e : SingleAccept acc => wordPair (x e.1) (List.ofFn e.2.val))
    (fun e => bitTape (z e.1).elem (forwardPoly (t e.1) e.2))

variable [Fintype A]

theorem GridOutputTime.pull (h : GridOutputTime x z t) (r : J → I)
    (env : WordTime y (fun j => x (r j))) :
    GridOutputTime y (fun j => z (r j)) (fun j => t (r j)) :=
  ⟨h.cells.pull r env, h.addr.pull r env, fun b => (h.labels b).pull r env⟩

theorem SingleTime.pull [Fintype B] (h : SingleTime x z t) (r : J → I)
    (env : WordTime y (fun j => x (r j))) :
    SingleTime y (fun j => z (r j)) (fun j => t (r j)) := by
  refine ⟨h.output.pull r env, ?_⟩
  let E := SingleAccept (fun j => acc (r j))
  let p (e : E) : SingleAccept acc := ⟨r e.1,e.2⟩
  have self := WordTime.self (fun e : E => wordPair (y e.1) (List.ofFn e.2.val))
  exact ((self.left.trans (env.reindex Sigma.fst)).pair self.right).trans (h.forward.reindex p)

theorem SingleTime.inverse (h : SingleTime x z t) (field : FieldTime x z)
    (count : WordTime x (fun i => marks (n i))) (cap : WordTime x (fun i => marks (k i))) :
    WordTime (fun e : SingleFit t => wordPair (x e.1) (bitTape (z e.1).elem e.2.val))
      (fun e => List.ofFn ((t e.1).equiv e.2).val) := by
  have self := WordTime.self
    (fun e : SingleFit t => wordPair (x e.1) (bitTape (z e.1).elem e.2.val))
  let r := fun e : SingleFit t => e.1
  exact (h.output.pull r self.left).inverse (field.pull r self.left)
    (self.left.trans (count.reindex r)) (self.left.trans (cap.reindex r)) (fun e => e.2) self.right

#print axioms SingleTime
#print axioms GridOutputTime.pull
#print axioms SingleTime.pull
#print axioms SingleTime.inverse

end Andreev.Bit
