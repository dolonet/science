import Grid.VerifierLoopGeometry

/-! Correctness of the uniform indexed program. -/
namespace Grid.Verifier.Loop.Layout
open Gate Finset

variable {d n N r k : ℕ} {X : Window d}
variable (L : Layout X n N) (b : Fin k → Bool) (f : Address X → Bool) (W : Payload X r)

theorem agree_spec (a : Fin r) :
    eval (read (L.entries b f (L.pack W))) (agree d n N r k a) = true ↔
      eval (W a) (consistent id) = true := by
  rw [agree,consistent,pairs_spec,eval_every,L.pair.surjective.forall]
  simp only [eval_same,existsPair_spec,eval_some,eval_both,diff_spec,eval_lit,
    decide_eq_true_eq,L.pair.surjective.exists]
  rfl

theorem at_spec (a : Fin r) (p : P n) :
    eval (read (L.entries b f (L.pack W))) (fitsAt d n N r k a p) = true ↔
      eval (W a) (inside id (L.pair p)) = true := by
  rw [fitsAt,inside,eval_over,eval_every,L.cell.surjective.forall]
  simp only [eval_imp,fits_one,eval_lit,decide_eq_true_eq]
  rfl

theorem ok_spec (full : Bool) (a : Fin r) :
    eval (read (L.entries b f (L.pack W))) (ok d n N r k full a) = true ↔
      Coherent (W a) ∧ Certificate.Check X full (readCode (W a)) := by
  apply Iff.trans _ (legal_spec (X:=X) id (W a) full)
  simp only [ok,legal,eval_both,agree_spec,eval_over,eval_found,pairs_spec,existsPair_spec,
    eval_every,eval_some,eval_imp,at_spec,L.cell.surjective.forall,L.cell.surjective.exists,
    L.pair.surjective.exists,L.pair.surjective.forall]
  rfl

theorem hit_spec (a : Fin r) (e : Fin N) :
    eval (read (L.entries b f (L.pack W))) (hit d n N r k a e) = true ↔
      (L.row e).val ∈ Certificate.decode X (readCode (W a)) := by
  apply Iff.trans _ (entry_spec (X:=X) id (W a) (L.row e))
  simp only [hit,accepts,existsPair_spec,eval_some,eval_over,eval_every,eval_both,eval_imp,
    eval_nand,colour_spec,eval_lit,decide_eq_true_eq,L.pair.surjective.exists,
    L.cell.surjective.forall]
  rfl

theorem run_pack (full : Bool) :
    run (L.entries b f (L.pack W)) full = true ↔ r ≤ N ∧ Correct X full b W f := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,program,eval_both,budget_spec,
    eval_over,ok_spec,eval_same,eval_found,hit_spec,Correct,L.row.surjective.forall]
  rfl

theorem run_spec (w : Fin r → Slot n → Bool) (full : Bool) :
    run (L.entries b f w) full = true ↔ r ≤ N ∧ Correct X full b (L.unpack w) f := by
  rw [← run_pack,L.pack_unpack]

theorem uniform_verifier (hx : X.Nonempty) (full : Bool) :
    represents X full f (Complexity.Projection.value b) ↔
      ∃ r ≤ N, ∃ w : Fin r → Slot n → Bool, run (L.entries b f w) full = true := by
  rw [represents_iff]
  constructor
  · intro h
    obtain ⟨r,hr,W,hW⟩ := of_dictionary (axes (Fin d)) hx full b f h
    have hu := hr.trans_eq L.size.2.symm
    exact ⟨r,hu,L.pack W,(L.run_pack b f W full).mpr ⟨hu,hW⟩⟩
  · rintro ⟨r,_,w,h⟩
    exact to_dictionary _ _ _ _ ((L.run_spec b f w full).mp h).2

end Grid.Verifier.Loop.Layout
