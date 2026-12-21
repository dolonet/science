import SelectSigns

namespace Andreev.Bit

open Andreev.Network Andreev.Signs

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K L : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, DecidableEq (V i)] [∀ i, Field (L i)] [∀ i, Fintype (L i)] {ι : ∀ i, K i →+* L i}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {w : ∀ i, Numbering (L i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

theorem PlacementTime.signSplit (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (cap : WordTime x (fun i => marks (k i))) (ord : ∀ i, SignOrder (z i))
    (root : ∀ i, 3000 * (Fintype.card (p i).T : ℝ) ≤ Real.sqrt (Fintype.card (K i)))
    (room : ∀ i, 1000 * (Fintype.card (p i).T : ℝ) * Real.sqrt (Fintype.card (K i)) +
      k i ≤ Fintype.card (K i))
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 1) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  obtain ⟨U, rows, zeros, test, keep, eq⟩ :=
    h.signSet field cap ord root room (fun i => RingHom.id (K i)) h₂
  obtain ⟨a, time⟩ := h.thinSplitTrace graph field test h₂ hq
  have ident : MapTime x z z
      (fun i r => RingHom.id (K i) r) := by
    refine MapTime.build _ field.size field.size ?_
    intro J B _ y s u _ hu
    exact hu
  exact h.traceTable graph field field ident time rows zeros keep
    (fun _ => disjoint_compl_right) eq

theorem PlacementTime.signPaired (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (cap : WordTime x (fun i => marks (k i))) (ord : ∀ i, SignOrder (z i))
    (root : ∀ i, 3000 * (Fintype.card (p i).T : ℝ) ≤ Real.sqrt (Fintype.card (K i)))
    (room : ∀ i, 1000 * (Fintype.card (p i).T : ℝ) * Real.sqrt (Fintype.card (K i)) +
      k i ≤ Fintype.card (K i))
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 2)
    (large : FieldTime x w) (embed : MapTime x z w (fun i r => ι i r))
    (hE : ∀ i, Fintype.card (L i) = Fintype.card (K i) ^ 2) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  obtain ⟨U, rows, zeros, test, keep, eq⟩ :=
    h.signSet field cap ord root room ι h₂
  obtain ⟨a, time⟩ := h.thinPairedTrace graph field test h₂ hq large embed hE
  exact h.traceTable graph field large embed time rows zeros keep
    (fun _ => disjoint_compl_right) eq

#print axioms PlacementTime.signSplit
#print axioms PlacementTime.signPaired

end Andreev.Bit
