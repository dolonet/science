import ColorLinear
import ColorLarge
import WatchMaps
import WatchRange

namespace Andreev.Bit

open Andreev.Network Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {p h k L B : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] {f : ∀ i, Numbering (ZMod (p i))}

def routeScale (n m l : ℕ) := 6000000 * (n + m + 1) * l

theorem watch_size (V E : Type) [Fintype V] [Fintype E] (l : ℕ) :
    2000000 * (Fintype.card V + Fintype.card (Fin 1 ⊕ Watch V E) + 1) * l ≤
      routeScale (Fintype.card V) (Fintype.card E) l := by
  apply Nat.mul_le_mul_right
  simp only [Watch, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Either numerical regime suffices for the three-color construction. -/
theorem GraphTime.generalLinear (g : GraphTime x v e d H) (field : FieldTime x z)
    (prime : FieldTime x f) (base : WordTime x (fun i => marks (p i)))
    (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (coords : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => coords i a j))
    (cap : WordTime x (fun i => marks (k i)))
    (card : ∀ i, Fintype.card (K i) = p i ^ h i)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2 ^ L i)
    (margin : ∀ i, let b := routeScale (Fintype.card (V i)) (Fintype.card (E i)) (L i)
      (2 ≤ h i ∧ p i * (4*b) ≤ k i ∧ 4*b ≤ p i ^ ((h i - 1)/2) ∧
        h i * p i * (4*b) + k i ≤ Fintype.card (K i)) ∨
      (p i ≤ 3 ∧ b^2 ≤ Fintype.card (K i) ∧ 4*b ≤ k i ∧ k i ≤ Fintype.card (K i) / 3)) :
    ∃ r : ∀ i, GraphTable (watchGraph (H i)) (K i) (k i),
      GraphTableTime x v (fun i => watchNum (v i) (e i)) z r := by
  have pos (i : I) : 1 ≤ routeScale (Fintype.card (V i)) (Fintype.card (E i)) (L i) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (hl i)
  refine g.watch.colorLinear field prime base dim emb coords coord cap card len hl hlen
    (fun i => watch_size (V i) (E i) (L i)) ?_ ?_
  · intro i
    rcases margin i with ⟨hh,hk,hd,hr⟩ | hsmall
    · rw [card i] at hr ⊢
      exact (watch_range (Fact.out : (p i).Prime).two_le hh (pos i) hk hd hr
        (m := 0) (Nat.zero_le _)).1
    · exact hsmall.2.1
  · intro i m hm le hs
    rcases margin i with ⟨hh,hk,hd,hr⟩ | ⟨small,_,hk,hu⟩
    · rw [card i] at hr
      exact (watch_range (Fact.out : (p i).Prime).two_le hh (pos i) hk hd hr le).2
    · rw [card i] at hs hu
      exact watch_small (Fact.out : (p i).Prime).two_le small hm hs le hk hu

#print axioms routeScale
#print axioms watch_size
#print axioms GraphTime.generalLinear

end Andreev.Bit
