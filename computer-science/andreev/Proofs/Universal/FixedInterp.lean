import OrbitTrace
import OffNodes

namespace Andreev.Subfield

open Function Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

theorem Extension.fixed_interp {S : Finset K} {p : K[X]}
    (hp : p ∈ degreeLT K S.card) (h : ∀ z ∈ S, p.eval (q.σ z) = q.σ (p.eval z)) :
    ∀ z : K, p.eval (q.σ z) = q.σ (p.eval z) := by
  let σ : K →+* K := q.σ.toAlgHom.toRingHom
  have eval_map_eq (z : K) : (p.map σ).eval (q.σ z) = q.σ (p.eval z) := by
    simpa only [eval₂_eq_eval_map, map_id, RingHom.comp_id] using
      (hom_eval₂ (p := p) (RingHom.id K) σ z).symm
  let embedding : K ↪ K := ⟨q.σ, q.σ.injective⟩
  have hp' : p.degree < (S.map embedding).card := by
    simpa only [Finset.card_map] using mem_degreeLT.mp hp
  have heq : p.map σ = p := by
    apply eq_of_degrees_lt_of_eval_finset_eq (S.map embedding)
      ((degree_map_le σ p).trans_lt hp') hp'
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ht
    exact (eval_map_eq z).trans (h z hz).symm
  intro z
  simpa only [heq] using eval_map_eq z

theorem Extension.fixed_iter {p : K[X]} (h : ∀ z, p.eval (q.σ z) = q.σ (p.eval z))
    (i : ℕ) (z : K) : p.eval (q.σ^[i] z) = q.step i (p.eval z) := by
  rw [q.step_apply]
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', h, ih]

#print axioms Andreev.Subfield.Extension.fixed_interp
#print axioms Andreev.Subfield.Extension.fixed_iter

end Andreev.Subfield
