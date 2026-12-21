import HighState
import SplitRow

namespace Andreev.Cuts

open Andreev.Projection Polynomial

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

/-- The same prefix state allows every suffix of the second graph. -/
theorem swap_suffix (S : Finset K) (f g : BoundedPolynomial K k)
    (same : state k S f.val.eval = state k S g.val.eval) :
    ∃ h : BoundedPolynomial K k, ∀ x : K,
      h.val.eval x = if x ∈ S then f.val.eval x else g.val.eval x := by
  let d := piece S f.val.eval - piece S g.val.eval
  have hd : d.natDegree ≤ k := (state_eq_iff _ _ _ _).mp same
  have degree : (g.val + d).natDegree ≤ k :=
    by simpa only [max_self] using natDegree_add_le_of_le g.property hd
  refine ⟨⟨g.val + d, degree⟩, ?_⟩
  intro x
  change (g.val + d).eval x = _
  dsimp only [d]
  rw [eval_add, eval_sub, piece_eval, piece_eval]
  by_cases hx : x ∈ S <;> simp [hx]

abbrev Record (K : Type) [Fintype K] (k : ℕ) :=
  K × (Fin (Fintype.card K - k - 1) → K)

theorem record_count (K : Type) [Fintype K] (hk : k < Fintype.card K) :
    Fintype.card (Record K k) = Fintype.card K ^ (Fintype.card K - k) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_succ']
  congr 1
  omega

def through (e : K ≃ Fin (Fintype.card K)) (t : K) :=
  Finset.univ.filter (fun x => e x ≤ e t)

theorem through_split (e : K ≃ Fin (Fintype.card K)) (T : Finset K)
    (j : ℕ) (hj : 0 < j) (ht : j ≤ T.card) :
    ∃ t ∈ T, (T ∩ through e t).card = j := by
  obtain ⟨t, h, cut⟩ := split_row e T j hj ht
  refine ⟨t,h,?_⟩
  have eq : T ∩ through e t = T.filter (fun x => e x ≤ e t) := by
    ext x
    simp [through]
  rw [eq, cut]

noncomputable def recordAt (e : K ≃ Fin (Fintype.card K)) (f : BoundedPolynomial K k)
    (t : K) : Record K k :=
  (t, state k (through e t) f.val.eval)

theorem exchange (e : K ≃ Fin (Fintype.card K)) (f g : BoundedPolynomial K k)
    {t u : K} (same : recordAt e f t = recordAt e g u) :
    t = u ∧ ∃ h : BoundedPolynomial K k, ∀ x : K,
      h.val.eval x = if e x ≤ e t then f.val.eval x else g.val.eval x := by
  have ht : t = u := congrArg Prod.fst same
  subst u
  obtain ⟨h,hh⟩ := swap_suffix (through e t) f g (congrArg Prod.snd same)
  exact ⟨rfl,h,fun x => by simpa [through] using hh x⟩

#print axioms swap_suffix
#print axioms record_count
#print axioms through_split
#print axioms exchange

end Andreev.Cuts
