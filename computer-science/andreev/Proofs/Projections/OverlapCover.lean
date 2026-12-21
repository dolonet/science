import BadDraw
import TernaryPairs
import UnionCount
import WideBlocks

namespace Andreev.Cuts

/-- Some seven-position blocks expand every half of the set of indices. -/
theorem overlap_cover (n : ℕ) (hn : 0 < n) :
    ∃ b : Fin (6*n) → Fin 7 → Fin (6*n), (∀ x, b x 0 = x) ∧
      ∀ I : Finset (Fin (6*n)), I.card = 3*n → 4*n ≤ (covers b I).card := by
  let V := Fin (6*n)
  let X := {p : Finset V × Finset V // p.1 ⊆ p.2 ∧ p.1.card = 3*n ∧ p.2.card = 4*n}
  let Y := V → Fin 6 → V
  let bad (p : X) (f : Y) := ∀ i ∈ p.val.1, ∀ b, f i b ∈ p.val.2
  have bound (p : X) :
      Fintype.card {f : Y // bad p f} ≤ (4*n)^(18*n) * (6*n)^(18*n) :=
    bad_draw _ _ p.property.2.1 p.property.2.2
  have small : 3^(6*n) * ((4*n)^(18*n) * (6*n)^(18*n)) < Fintype.card Y := by
    simpa only [Y, V, Fintype.card_fun, Fintype.card_fin] using draw_room n hn
  obtain ⟨f, good⟩ := avoid_all bad _ _ (ternary_pairs (6*n) (3*n) (4*n)) bound small
  refine ⟨positions f, fun _ => rfl, ?_⟩
  intro I hi
  by_contra! h
  have room : 4*n ≤ Fintype.card (Fin (6*n)) := by rw [Fintype.card_fin]; omega
  obtain ⟨J, sub, card, contained⟩ := bad_pair f I (4*n) h.le room
  exact good ⟨(I,J),sub,hi,card⟩ contained

#print axioms overlap_cover

end Andreev.Cuts
