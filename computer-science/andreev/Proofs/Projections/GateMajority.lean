import MajorityBound
import GateErrors
import LiteralCube

namespace Andreev.Modular

variable {p t d m : ℕ} [Fact p.Prime] {I L G : Type} [DecidableEq I] [Fintype I] [Fintype G]

theorem majority_size (c : Net p L G) (hd : c.depth ≤ d) (ht : 0 < t)
    (b : L → Finset I → Bool) (hb : ∀ j, Deg I (ZMod p) 1 (fun x => flag p (b j x)))
    (hi : Fintype.card I = 2*m+1) (room : 16*((factor p t)^d + 1)^2 ≤ m+1)
    (ok : ∀ x, c.actual (fun j => b j x) c.output = true ↔ m < x.card) :
    2^t ≤ 4 * Fintype.card G := by
  obtain ⟨E,P,small,hp,good⟩ := approximate c hd ht b hb
  have large := majority_bound hi room hp
  have sub : (Finset.univ.filter (fun x => P x ≠ maj m x)).card ≤ E.card := by
    apply Finset.card_le_card
    intro x hx
    by_contra he
    apply (Finset.mem_filter.mp hx).2
    rw [good x he]
    simp only [flag, maj, ok x]
  rw [hi] at small
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*m+1))
  calc
    _ ≤ p^t * (4 * E.card) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _) (large.trans (Nat.mul_le_mul_left 4 sub))
    _ = 4 * (p^t * E.card) := by ring
    _ ≤ _ := by rw [Nat.mul_assoc 4 (Fintype.card G)]; exact Nat.mul_le_mul_left _ small

theorem finite_modular {K : Type} [Field K] [Fintype K] {k : ℕ}
    (c : Net p (K × K) G) (hd : c.depth ≤ d) (ht : 0 < t)
    (below : k < Fintype.card K)
    (room : 16*((factor p t)^d + 1)^2 ≤ m+1)
    (fit : (48504000000 : ℝ) * ((32*(2*m+1)^2 : ℕ) : ℝ) ≤
      Andreev.Bit.pointBound (Fintype.card K) k)
    (ok : c.Computes (ExistsGraph K k)) :
    2^t ≤ 4 * Fintype.card G := by
  obtain ⟨b,hb,h⟩ := majority_table (p := p) K below fit
  exact majority_size c hd ht b hb (Fintype.card_fin _) room
    (fun x => (ok _).trans (h x))

#print axioms majority_size
#print axioms finite_modular

end Andreev.Modular
