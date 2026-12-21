import TraceTable
import MatrixTime
import TableCost

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} {K W : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap : I → ℕ} {U : ∀ i, (W i → Bit) → (Fin (s i) → Bool) → Prop}

/-- Entries of the common table in the all-zero setting, plus both switch
lists via their binary values on every symbol. No program is needed. -/
structure TraceListing (x : I → List A) (k : ∀ i, Numbering (K i))
    (w : ∀ i, Numbering (W i)) (num : Numbering Bit)
    (t : ∀ i, TraceTable (K i) (W i) (s i) (cap i) (U i)) : Prop where
  size : SizeTime x w
  address : MapTime x (fun i => Numbering.fin (s i)) k (fun i => (t i).address)
  switch : MapTime x w k (fun i => (t i).switch)
  label : ∀ b, MapTime x (fun i => Numbering.fin (s i)) k (fun i j => (t i).label j b)
  plane : MatrixTime x w k (fun _ => num) (fun i j y => (t i).plane j y)
  cells : TestTime x (fun i => (k i).prod (k i)) (fun i a => a.2 ∈ (t i).rows 0 a.1)

theorem TraceListing.pull [Fintype A] {J : Type*} {B : Type} {x : I → List A} {y : J → List B}
    {k : ∀ i, Numbering (K i)} {w : ∀ i, Numbering (W i)} {num : Numbering Bit}
    {t : ∀ i, TraceTable (K i) (W i) (s i) (cap i) (U i)}
    (h : TraceListing x k w num t) (r : J → I) (env : WordTime y (fun j => x (r j))) :
    TraceListing y (fun j => k (r j)) (fun j => w (r j)) num (fun j => t (r j)) :=
  ⟨h.size.pull r env, h.address.pull r env, h.switch.pull r env, fun b => (h.label b).pull r env,
    h.plane.pull r env, h.cells.pull r env⟩

#print axioms TraceListing
#print axioms TraceListing.pull

end Andreev.Bit
