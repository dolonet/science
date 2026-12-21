import AllLocal
import SelectWord
import BlockPredicate

namespace Andreev.Cuts

open Andreev.Network Andreev.Unroll

/-- Only the indicator bits are inputs. The auxiliary gate values are internal. -/
theorem block_verifier : ∃ C : ℕ, 0 < C ∧
    ∀ (v : ℕ), 0 < v → ∀ b : Fin v → Fin 7 → Fin v, (∀ i, b i 0 = i) →
    ∃ (n m : ℕ) (c : RawCircuit n m) (e : Fin n ≃ Fin v × Pattern),
      m ≤ C*v ∧ ∀ a, c.accepted a ↔ ∃ z, a = selectBits e (blockWord b z) := by
  obtain ⟨g,_,localTests⟩ := all_local Probe
  refine ⟨Fintype.card Pattern + 1 + g, by omega, ?_⟩
  intro v hv b first
  let n := Fintype.card (Fin v × Pattern)
  let e : Fin n ≃ Fin v × Pattern := (Fintype.equivFin _).symm
  let read (i : Fin v) (a : Probe) := e.symm (b i a.1, a.2)
  obtain ⟨c,ok⟩ := localTests read (fun _ => checkBlock) hv
  refine ⟨n,total n g v,c,e,?_,?_⟩
  · have eq : n = v*Fintype.card Pattern := by simp only [n, Fintype.card_prod,
      Fintype.card_fin]
    unfold total
    rw [eq, add_mul, add_mul, one_mul, mul_comm (Fintype.card Pattern)]
    omega
  · intro a
    rw [ok, check_blocks b first (fun t => a (e.symm t))]
    apply exists_congr
    intro z
    constructor
    · intro h
      funext i
      simpa only [e.symm_apply_apply, selectBits] using congrFun h (e i)
    · rintro rfl
      funext i
      simp only [selectBits,e.apply_symm_apply]

#print axioms block_verifier

end Andreev.Cuts
