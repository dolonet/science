import CostCatalogue
import Andreev.Joint

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)

def openTable : Andreev.Projection.Table K K (BoundedPolynomial K k) where
  value f z := f.val.eval z
  marked z y := ∃ u, (t.read u).matrix z y = true

def openPred (a : Fin b ⊕ Fin s → Bool) : Prop :=
  t.pred (fun j => a (.inl j)) (fun i => a (.inr i))

abbrev Pass (u : Input b) :=
  {p : BoundedPolynomial K k // ∀ z, (t.read u).matrix z (p.val.eval z) = true}

#print axioms openTable
#print axioms openPred

end Andreev.Cost.Catalogue
