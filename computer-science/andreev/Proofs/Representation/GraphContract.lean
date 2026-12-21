import CompareGraph
import ListProjection

/-! Composition at the two ends of the graph construction. -/

namespace Andreev.Network

open DG285.Grid DG29.NW Andreev.Projection

variable {V E K : Type} [Field K] {n s : ℕ}

def Models (H : Graph V E (Fin n)) (c : Circuit n s) : Prop :=
  ∃ e : {f // H.Passes f} ≃ {b // accepted c b},
    ∀ f i, H.hit f.val (H.data i) = (e f).val i

/-- Only the input edges have to be exposed at this interface. The full
comparison construction also supplies rows for internal edges. -/
def Represented (H : Graph V E (Fin n)) (K : Type) [Field K] (k : ℕ) : Prop :=
  ∃ (marked : K → K → Prop) (addr : Fin n ↪ K) (lists : LabeledLists addr marked)
    (e : {f // H.Passes f} ≃
      {p : BoundedPolynomial K k // ∀ x, marked x (p.val.eval x)}),
    ∀ f i, (e f).val.val.eval (addr i) ∈ lists.symbols i (H.hit f.val (H.data i))

theorem witness_of_graph (H : Graph V E (Fin n)) (c : Circuit n s)
    (h : Models H c) {k : ℕ} (a : Represented H K k) :
    Nonempty (CircuitListWitness K c k) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨S, addr, lists, g, hg⟩ := a
  refine ⟨⟨S, addr, lists, g.symm.trans e, ?_⟩⟩
  intro p i
  have hh := hg (g.symm p) i
  rw [g.apply_symm_apply, he] at hh
  exact hh

end Andreev.Network

#print axioms Andreev.Network.witness_of_graph
