import CostPrograms
import ReadableTable

namespace Andreev.Cost

open DG285.ProgramCost Andreev.Network

/-- A common matrix with b labelled switches and s data rows. The
readable table at each setting supplies the bijection and its readout. -/
structure Catalogue (K : Type) [Field K] (k s b B : ℕ) where
  pred : Input b → Input s → Prop
  read : ∀ u, ReadableTable K k (pred u)
  address : ∀ u v, (read u).address = (read v).address
  labels : ∀ u v, (read u).symbols = (read v).symbols
  switch : Fin b ↪ K
  separate : ∀ u i j, (read u).address i ≠ switch j
  lists : Fin b → Bool → Finset K
  disjoint : ∀ j, Disjoint (lists j false) (lists j true)
  control : ∀ u j y, (read u).matrix (switch j) y = true ↔ y ∈ lists j (u j)
  fixed : ∀ u v z, (∀ j, switch j ≠ z) → (read u).matrix z = (read v).matrix z
  small : ∀ u, ∃ g ≤ B*s, ∃ c : RawCircuit s g, ∀ x, c.accepted x ↔ pred u x
  realizes : ∀ {n g} (c : RawCircuit n g) (_ : g ≤ s) (hn : n ≤ s),
    ∃ u, ∀ x, pred u x ↔ padded hn c.accepted x

variable {K : Type} [Field K] {k s b B : ℕ}

def Catalogue.DataWidth (t : Catalogue K k s b B) (H : ℕ) : Prop :=
  ∀ u i a, ((t.read u).symbols i a).card ≤ H

def Catalogue.SwitchWidth (t : Catalogue K k s b B) (H : ℕ) : Prop :=
  ∀ j a, (t.lists j a).card ≤ H

def Catalogue.SingleData (t : Catalogue K k s b B) : Prop :=
  ∀ u i a, ((t.read u).symbols i a).card = 1

def Catalogue.SingleSwitches (t : Catalogue K k s b B) : Prop :=
  ∀ j a, (t.lists j a).card = 1

#print axioms Catalogue
#print axioms Catalogue.DataWidth
#print axioms Catalogue.SwitchWidth
#print axioms Catalogue.SingleData
#print axioms Catalogue.SingleSwitches

end Andreev.Cost
