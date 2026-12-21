import OrbitRule
import PacketValues

namespace Andreev.Subfield

open Function Polynomial

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V} (b : OrbitBasis a)

theorem OrbitBasis.packet_pair (t : Tune q) (l : V × V → K)
    (hl : ∀ j, q.σ (l j) = l j) {f p Z : K[X]}
    (hf : ∀ z, f.eval (q.σ z) = q.σ (f.eval z))
    (hp : ∀ z, p.eval (q.σ z) = q.σ (p.eval z)) (deg : p ∈ degreeLT K b.B.card)
    (eq : ∀ z, Z.eval z = p.eval z + t.β * f.eval z) :
    (∀ j, t.line (Z.eval (b.t j)) ∧ t.test (l j) (Z.eval (b.w j))) ↔
      b.Back (fun j => t.read (l j) (f.eval (b.t j))) p := by
  have rule (j : V × V) :
      t.line (Z.eval (b.t j)) ∧ t.test (l j) (Z.eval (b.w j)) ↔
        p.eval (b.t j) = t.read (l j) (f.eval (b.t j)) := by
    have link : q.σ (Z.eval (b.w j)) =
        p.eval (b.t j) + q.σ t.β * f.eval (b.t j) := by
      rw [eq, map_add, map_mul, ← hp, ← hf]
      rfl
    rw [eq (b.t j)]
    exact t.rule (hl j) _ _ _ link
  constructor
  · intro h
    refine ⟨deg, fun j i => ?_⟩
    change p.eval (q.σ^[i.val] (b.t j)) =
      q.step i.val (t.read (l j) (f.eval (b.t j)))
    rw [q.fixed_iter hp, (rule j).mp (h j)]
  · intro h j
    let zero : Fin r := ⟨0, Nat.zero_lt_of_lt q.length⟩
    exact (rule j).mpr (h.2 j zero)

#print axioms Andreev.Subfield.OrbitBasis.packet_pair

end Andreev.Subfield
