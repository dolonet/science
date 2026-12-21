import PolyDivision

namespace Andreev.Bit

open Polynomial DG285.Membership

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {x : I → List A} {p m : I → ℕ} [∀ t, Fact (p t).Prime]
  {f g : ∀ t, Polynomial (ZMod (p t))}

private noncomputable def test {r : ℕ} (f g : Polynomial (ZMod r)) [Fact r.Prime] (b : ℕ)
    (c : Fin (FieldInput.Q f)) (z : Fin (r^b)) : Bool :=
  decide (g = f * polyRep b z + polyRep f.natDegree c)

/-- Check one proposed residue, searching all bounded quotients.
The search space itself must be constructible in unary. -/
theorem PolyCost.testResidue (c : ∀ t, Fin (FieldInput.Q (f t)))
    (hf : PolyCost x f) (hg : PolyCost x g) (limit : ∀ t, (g t).natDegree < m t)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (FieldInput.Q (f t))))
    (bound : WordTime x (fun t => marks (m t)))
    (space : WordTime x (fun t => marks (p t ^ m t)))
    (rem : WordTime x (fun t => marks (c t).val))
    (monic : ∀ t, (f t).Monic) :
    WordTime x (fun t => [decide (FieldInput.residueIndex (f t) (g t) = c t)]) := by
  let J := (t : I) × Fin (p t ^ m t)
  let r (a : J) := a.1
  let old (a : J) := x a.1
  let pos (a : J) := marks a.2.val
  have data := WordTime.fst old pos
  letI : ∀ a : J, Fact (p (r a)).Prime := fun a => inferInstanceAs (Fact (p a.1).Prime)
  refine (WordTime.anyFin (fun t => test (f t) (g t) (m t) (c t)) space ?_).congr
    (fun _ => rfl) ?_
  · exact PolyCost.divisionCheck (p := fun a : J => p (r a)) (m := fun a => m (r a))
      (fun a => c (r a)) (fun a => a.2) (hf.reindex r data) (hg.reindex r data)
      (fun a => limit (r a)) (data.trans (base.reindex r)) (data.trans (degree.reindex r))
      (data.trans (order.reindex r)) (data.trans (bound.reindex r)) (data.trans (space.reindex r))
      (data.trans (rem.reindex r)) (WordTime.snd old pos)
  · intro t
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_finRange,true_and,test,decide_eq_true_eq]
    exact (residue_iff _ (monic t) _ _ (limit t) _).symm

/-- Find the unique residue. Neither the number of residues nor the
quotient search space is supplied free of charge. -/
theorem PolyCost.residue
    (hf : PolyCost x f) (hg : PolyCost x g) (limit : ∀ t, (g t).natDegree < m t)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (FieldInput.Q (f t))))
    (bound : WordTime x (fun t => marks (m t)))
    (space : WordTime x (fun t => marks (p t ^ m t)))
    (monic : ∀ t, (f t).Monic) :
    WordTime x (fun t => marks (FieldInput.residueIndex (f t) (g t)).val) := by
  let J := (t : I) × Fin (FieldInput.Q (f t))
  let r (a : J) := a.1
  let old (a : J) := x a.1
  let pos (a : J) := marks a.2.val
  have data := WordTime.fst old pos
  letI : ∀ a : J, Fact (p (r a)).Prime := fun a => inferInstanceAs (Fact (p a.1).Prime)
  refine WordTime.uniqueFin
    (fun t c => decide (FieldInput.residueIndex (f t) (g t) = c)) order ?_
    (fun t => FieldInput.residueIndex (f t) (g t)) (by simp [eq_comm])
  exact PolyCost.testResidue (p := fun a : J => p (r a)) (m := fun a => m (r a))
    (fun a => a.2) (hf.reindex r data) (hg.reindex r data)
    (fun a => limit (r a)) (data.trans (base.reindex r)) (data.trans (degree.reindex r))
    (data.trans (order.reindex r)) (data.trans (bound.reindex r)) (data.trans (space.reindex r))
    (WordTime.snd old pos) (fun a => monic (r a))

#print axioms PolyCost.testResidue
#print axioms PolyCost.residue

end Andreev.Bit
