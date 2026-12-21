import ColorGeneral

namespace Andreev.Bit

open Andreev.Network Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {p h k L B : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] {f : ∀ i, Numbering (ZMod (p i))}
  {Y : I → Type} [∀ i, Field (Y i)] [∀ i, Fintype (Y i)]
  {y : ∀ i, Numbering (Y i)} {ι : ∀ i, K i →+* Y i}
/-- A fixed set of two outcome lists for every comparison, in every characteristic. -/
theorem GraphTime.comparisonTable (g : GraphTime x v e d H) (field : FieldTime x z)
    (prime : FieldTime x f) (base : WordTime x (fun i => marks (p i)))
    (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (coords : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => coords i a j))
    (cap : WordTime x (fun i => marks (k i)))
    (card : ∀ i, Fintype.card (K i) = p i ^ h i)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2 ^ L i)
    (ext : FieldTime x y) (embed : MapTime x z y (fun i a => ι i a))
    (order : ∀ i, Fintype.card (Y i) = Fintype.card (K i)^2)
    (margin : ∀ i, let b := routeScale (Fintype.card (V i)) (Fintype.card (E i)) (L i)
      b^2 ≤ Fintype.card (K i) ∧ 4*b ≤ k i ∧ k i ≤ Fintype.card (K i) / 3) :
    ∃ r : ∀ i, GraphTable (watchGraph (H i)) (K i) (k i),
      GraphTableTime x v (fun i => watchNum (v i) (e i)) z r := by
  let small (i : I) := p i ≤ 3
  have test : WordTime x (fun i => [truthBit (small i)]) := by
    refine (base.lt (WordTime.fixed x (marks 4))).ofDecide.congr (fun _ => rfl) ?_
    intro i
    simp [small, Nat.lt_succ_iff]
  refine GraphTableTime.cases test ?_ ?_
  · let s := @Subtype.val I small
    have env := WordTime.self (fun i => x (s i))
    exact (g.pull s env).generalLinear (field.pull s env) (prime.pull s env)
      (base.reindex s) (dim.reindex s) (emb.pull s env) (fun j => coords (s j))
      (coord.pull s env) (cap.reindex s) (fun j => card (s j)) (len.reindex s)
      (fun j => hl (s j)) (fun j => hlen (s j)) (fun j => Or.inr ⟨j.property,margin (s j)⟩)
  · let s := @Subtype.val I (fun i => ¬small i)
    have env := WordTime.self (fun i => x (s i))
    have big (i : I) : 1000000 * (Fintype.card (V i) + Fintype.card (Fin 1 ⊕ Watch (V i) (E i)) + 1)
        * L i ≤ routeScale (Fintype.card (V i)) (Fintype.card (E i)) (L i) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1000000 ≤ 2000000))).trans
        (watch_size _ _ _)
    refine (g.watch.pull s env).colorLarge (p := fun j => p (s j)) (ι := fun j => ι (s j))
      (field.pull s env) (ext.pull s env) (embed.pull s env) (fun j => order (s j))
      ?_ (cap.reindex s) (len.reindex s) (fun j => hl (s j)) (fun j => hlen (s j))
      (fun j => (Nat.pow_le_pow_left (big (s j)) 2).trans (margin (s j)).1) ?_
      (fun j => (margin (s j)).2.2)
    · intro j
      have hh : ¬p (s j) ≤ 3 := j.property
      have ne : p (s j) ≠ 4 := fun he =>
        (by decide : ¬Nat.Prime 4) (he ▸ (Fact.out : (p (s j)).Prime))
      change 5 ≤ p (s j)
      omega
    · intro j
      exact (big (s j)).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (margin (s j)).2.1)

#print axioms GraphTime.comparisonTable

end Andreev.Bit
