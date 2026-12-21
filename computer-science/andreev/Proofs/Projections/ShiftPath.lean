import ShiftCycle
import OrbitOrder

namespace Andreev.Direct

theorem bits_card (d : ℕ) : Fintype.card (Bits d) = 2^d := by
  simp [Bits, Fintype.card_fun]

/-- Consecutive words in a shift cycle, from any designated first word. -/
theorem shift_path {d n : ℕ} (a : Bits d) (size : n ≤ 2^d) :
    ∃ e : Fin n ↪ Bits d, (∀ i : Fin n, i.val = 0 → e i = a) ∧
      ∀ i j : Fin n, j.val = i.val+1 → Shift (e i) (e j) := by
  obtain ⟨f,step,all⟩ := shift_cycle a
  obtain ⟨⟨order,atIndex⟩,_⟩ := orbit_order f a all
  have bound : n ≤ Fintype.card (Bits d) := by rwa [bits_card]
  let e := (Fin.castLEEmb bound).trans order.toEmbedding
  have coord (i : Fin n) : e i = (f : Bits d → Bits d)^[i.val] a :=
    atIndex (Fin.castLE bound i)
  refine ⟨e,fun i hi => ?_,fun i j h => ?_⟩
  · rw [coord, hi]; rfl
  · rw [coord, coord, h, Function.iterate_succ_apply']
    exact step _

theorem tour_path {d n : ℕ} (size : n ≤ 2^d) :
    ∃ e : Fin n ↪ Bits d, ∀ i j : Fin n, j.val = i.val+1 → Shift (e j) (e i) := by
  obtain ⟨e,_,step⟩ := shift_path (fun _ => false) size
  refine ⟨Fin.revPerm.toEmbedding.trans e,fun i j h => ?_⟩
  apply step
  change n - (i.val + 1) = n - (j.val + 1) + 1
  omega

#print axioms bits_card
#print axioms shift_path
#print axioms tour_path

end Andreev.Direct
