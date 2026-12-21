import GraphTable
import CopyDelta

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Polynomial

variable {V E D K L : Type} [Field K] [Fintype K] [DecidableEq K] [Field L]
  {H : Graph V E D} {k : ℕ} [DecidableEq V]
  {ι : K →+* L} {U Z : Finset K} {m : ℕ}

abbrev PlacedGraph.data (p : PlacedGraph H K k) : D ↪ p.T :=
  H.data.trans p.copy.place

/-- All constraints, the marked rows and the exact forward polynomial refer to
the same equivalence of signed labelings. -/
theorem PlacedGraph.fromTrace (p : PlacedGraph H K k)
    (a : TraceData ι (fun t => p.addr t) p.atAnchor p.space p.pin U m)
    (keep : ∀ t, p.addr t ∈ U) (disj : Disjoint U Z) (cap : k = Z.card + m) :
    let readP := fun t u => a.read t (u / (rootProduct Z).eval (p.addr t))
    ∃ r : GraphTable H K k,
      r.address = p.data.trans p.addr ∧
      r.marked = (fun z => {u | u ∈ paddedRow U Z a.row z ∧
        ∀ t, p.addr t = z → p.copy.test t (readP t u)}) ∧
      r.read = (fun i u => readP (p.data i) u) ∧
      ∃ δ : {f // H.Passes f} → Pinned p.space p.atAnchor p.pin,
        (∀ f, (δ f).val = p.delta f.val) ∧
        ∀ f, (r.encode f).val = rootProduct Z * (a.F (δ f)).val := by
  obtain ⟨G, diff, hit⟩ := p.deltaEquiv
  obtain ⟨F, reads, image⟩ := a.rows keep
  obtain ⟨R, readR, poly⟩ := exact_padding (fun t => p.addr t) U Z p.atAnchor p.pin
    p.space k m disj cap keep a.row a.read F reads p.copy.test
  let readP := fun t u => a.read t (u / (rootProduct Z).eval (p.addr t))
  let marked := fun z => {u | u ∈ paddedRow U Z a.row z ∧
    ∀ t, p.addr t = z → p.copy.test t (readP t u)}
  refine ⟨⟨p.data.trans p.addr, marked, fun i => readP (p.data i), G.trans R, ?_⟩,
    rfl, rfl, rfl, fun f => (G f).val, diff, ?_⟩
  · intro f i
    exact (readR (G f) (p.data i)).trans (hit f (H.data i))
  · intro f
    exact (poly (G f)).trans (congrArg (fun P => rootProduct Z * P) (image (G f).val))

#print axioms PlacedGraph.data
#print axioms PlacedGraph.fromTrace

end Andreev.Bit
