import SmallGraph

namespace Andreev.Bit

open Andreev.Network Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {p h k L B : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] {f : ∀ i, Numbering (ZMod (p i))}

/-- Construct a linear three-color table after routing the graph with its palette edges. -/
theorem GraphTime.colorLinear (g : GraphTime x v e d H) (field : FieldTime x z)
    (prime : FieldTime x f) (base : WordTime x (fun i => marks (p i)))
    (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (coords : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => coords i a j))
    (cap : WordTime x (fun i => marks (k i)))
    (card : ∀ i, Fintype.card (K i) = p i ^ h i)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2 ^ L i)
    (big : ∀ i, 2000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i ≤ B i)
    (sq : ∀ i, (B i)^2 ≤ Fintype.card (K i))
    (room : ∀ i m, 0 < m → 6 * m ≤ B i →
      (200 : ℝ) * (↑(6 * m : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card (K i)) →
      2 < h i ∧ 7 * m ≤ p i ^ ((h i - 1) / 2) ∧ (p i - 1) * (7 * m) ≤ k i + 1 ∧
        h i * ((p i - 1) * (7 * m)) + m + k i ≤ p i ^ h i) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  classical
  letI : ∀ i, Fintype (Edges (H i)) := fun i => inferInstance
  have budget (i : I) :
      1000000 * (Fintype.card (V i) + Fintype.card (Edges (H i)) + 1) * L i ≤ B i := by
    have edges := pin_edges_card_le (H i)
    apply le_trans _ (big i)
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨placed, time, _⟩ := (g.pins.placement (k := B) field len hl hlen
    (fun i => (Nat.pow_le_pow_left (budget i) 2).trans (sq i)) budget).2
  have fit (i : I) := room i _ (placed i).pos (placed i).limit (placed i).small
  letI : ∀ i, Nonempty (placed i).T := fun i =>
    Fintype.card_pos_iff.mp (placed i).pos
  obtain ⟨a, table⟩ := field.linearTable prime base dim emb coords coord cap
    time.size time.addr (fun i => (placed i).addr.injective)
    (fun i => (placed i).left) (fun i => (placed i).right) time.left.coeff time.right.coeff
    card (fun i => (fit i).1) (fun i => (fit i).2.1) (fun i => (fit i).2.2.1)
    (fun i => (fit i).2.2.2.trans_eq (card i).symm)
  exact time.vectorTable (a := a) g field prime table

#print axioms GraphTime.colorLinear

end Andreev.Bit
