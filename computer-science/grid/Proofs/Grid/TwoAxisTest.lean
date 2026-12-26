import Grid.IsolationVectors
import Grid.UniformLimitsCorrections

/-! The representative of a figure may start outside the window.
The two-coordinate examples use the actual lattice order and face sum. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {U X : Finset G}

theorem proposition5_arbitrary (o : Anchor G) (hu : U.Nonempty) :
    IsSearch X (figure X U) ↔ (fits X U).card = 1 := by
  by_cases hh : (fits X U).Nonempty
  · obtain ⟨z,hz⟩ := hh
    have H := proposition5 o (nonempty_shift.mpr hu) ((fits_iff hu).mp hz)
    rwa [figure_eq hu,fits_shift hu,shift_card] at H
  · have hf := not_nonempty_iff_eq_empty.mp hh
    rw [hf,card_empty]
    refine ⟨?_,fun h => False.elim (by omega)⟩
    rintro ⟨A,B,T,h,e⟩
    obtain ⟨z,hz⟩ := h.active
    have hd := h.black_mem hz
    rw [← e,figure,hf,image_empty] at hd
    exact False.elim (not_mem_empty _ hd)

namespace Examples
def pair (a b : ℤ) (i : Fin 2) : ℤ := if i=0 then a else b

theorem two_minima :
    let U : Finset (Fin 2 → ℤ) := {pair 1 2,pair 2 1}
    (∀ x ∈ U, toLex (pair 1 2) ≤ toLex x) ∧ pair 1 2 ∈ U ∧ low U = pair 1 1 ∧ pair 1 1 ∉ U := by
  let U : Finset (Fin 2 → ℤ) := {pair 1 2,pair 2 1}
  have hh : U.Nonempty := ⟨pair 1 2,mem_insert_self ..⟩
  refine ⟨?_,mem_insert_self ..,?_,by decide⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    · rw [mem_singleton.mp hx]
      apply Or.inr; refine ⟨0,fun j hj => False.elim (not_lt_of_ge (Fin.zero_le j) hj),by decide⟩
  · funext i
    obtain ⟨⟨x,hx,he⟩,hl⟩ := low_spec hh i
    have ha := hl (pair 1 2) (mem_insert_self ..)
    have hb := hl (pair 2 1) (mem_insert_of_mem (mem_singleton_self _))
    simp only [U,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> by_cases hi : i=0 <;> simp [U,pair,hi] at he ha hb ⊢ <;> omega

open Estimates

theorem near_square {N : ℕ} (h : 3 ≤ N) (z : ℚ) :
    let n := pair N (N-1)
    area n 0 = N-1 ∧ area n 1 = N ∧ z^area n 1 = z^area n 0*z ∧
      activeFaceSum n z = z^(N-1)*(1+z) := by
  let n := pair N (N-1)
  have he : nonunit n = {0,1} := by
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> simp [nonunit,n,pair] <;> omega
  have ha : area n 0 = N-1 := by
    rw [area,show (univ : Finset (Fin 2)).erase 0 = {1} by decide,prod_singleton]
    simp [n,pair]
  have hb : area n 1 = N := by
    rw [area,show (univ : Finset (Fin 2)).erase 1 = {0} by decide,prod_singleton]
    simp [n,pair]
  have hc : z^(N-1)*z = z^N := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  refine ⟨ha,hb,by rw [ha,hb,hc],?_⟩
  change activeFaceSum n z = _
  rw [activeFaceSum,he,sum_insert (by decide),sum_singleton,ha,hb,mul_add,mul_one,hc]

end Examples
end Grid
