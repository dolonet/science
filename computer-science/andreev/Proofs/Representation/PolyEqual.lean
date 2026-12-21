import PolyCost

namespace Andreev.Bit

open Polynomial

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {x : I → List A} {p : I → ℕ} {f g : ∀ t, Polynomial (ZMod (p t))}

theorem PolyCost.reindex (hf : PolyCost x f) {J : Type u} {B : Type} [Fintype B]
    {y : J → List B} (r : J → I) (h : WordTime y (fun s => x (r s))) :
    PolyCost y (fun s => f (r s)) := by
  intro K D _ z a j hz hj
  exact hf _ (r ∘ a) j (hz.trans (h.reindex a)) hj

theorem WordTime.equal {m n : I → ℕ} (a : WordTime x (fun t => marks (m t)))
    (b : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => [decide (m t = n t)]) := by
  refine ((a.le b).cond (b.le a) (WordTime.fixed x [false])).congr (fun _ => rfl) ?_
  intro t
  rcases lt_trichotomy (m t) (n t) with h | h | h
  · simp [h.le, not_le_of_gt h, h.ne]
  · simp [h]
  · simp [not_le_of_gt h, h.ne']

theorem PolyCost.equal [∀ t, NeZero (p t)] (hf : PolyCost x f) (hg : PolyCost x g)
    {d : I → ℕ} (count : WordTime x (fun t => marks (d t)))
    (df : ∀ t, (f t).natDegree < d t) (dg : ∀ t, (g t).natDegree < d t) :
    WordTime x (fun t => [decide (f t = g t)]) := by
  let J := (t : I) × Fin (d t)
  let env (a : J) := x a.1
  let idx (a : J) := marks a.2.val
  let check (t : I) (i : Fin (d t)) := decide
    (((f t).coeff i.val).val = ((g t).coeff i.val).val)
  have old := WordTime.fst env idx
  have pos := WordTime.snd env idx
  have readF := hf _ Sigma.fst (fun a : J => a.2.val) old pos
  have readG := hg _ Sigma.fst (fun a : J => a.2.val) old pos
  refine (WordTime.allFin check count (readF.equal readG)).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, check, decide_eq_true_eq, true_implies]
  constructor
  · intro h
    ext i
    by_cases hi : i < d t
    · simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod (p t))) (h ⟨i,hi⟩)
    · rw [coeff_eq_zero_of_natDegree_lt ((df t).trans_le (le_of_not_gt hi)),
        coeff_eq_zero_of_natDegree_lt ((dg t).trans_le (le_of_not_gt hi))]
  · intro h i
    rw [h]

#print axioms PolyCost.reindex
#print axioms WordTime.equal
#print axioms PolyCost.equal

end Andreev.Bit
