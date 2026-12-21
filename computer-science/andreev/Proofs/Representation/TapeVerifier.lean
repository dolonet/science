import TapeRows

namespace Andreev.Bit

open Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {q k : I → ℕ} {K : I → Type} [∀ t, Field (K t)]
  {M : ∀ t, Fin (q t*q t) → Bool} {nz : I → Bool} {w : I → List Bool}

/-- The verifier checks the shape of the raw string before using it as a
coefficient array. There is no promise on its contents or length. -/
theorem WordTime.acceptTape (e : ∀ t, Fin (q t) ≃ K t)
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (matrix : WordTime x (fun t => List.ofFn (M t)))
    (mode : WordTime x (fun t => [nz t]))
    (bits : WordTime x w) :
    WordTime x (fun t => [truthBit (AcceptTape (e t) (k t) (M t) (nz t) (w t))]) := by
  refine (WordTime.validArray (degree.add (WordTime.fixed x (marks 1))) width bits).cases ?_ ?_
  · let J := {t : I // Andreev.Bit.validArray (k t + 1) (q t) (w t) = true}
    let r (j : J) := j.val
    have hex (j : J) : ∃ f : BoundedPolynomial (K (r j)) (k (r j)), bitTape (e (r j)) f = w (r j) :=
      (validTape_iff (e (r j)) _).mp j.property
    choose f hf using hex
    have tape := (bits.reindex r).congr (fun _ => rfl) (fun j => (hf j).symm)
    refine (WordTime.eligible (fun j => e (r j)) f (width.reindex r)
      (degree.reindex r) (zero.reindex r) (addTable.reindex r) (mulTable.reindex r)
      (matrix.reindex r) (mode.reindex r) tape).congr (fun _ => rfl) ?_
    intro j
    rw [← hf j,acceptTape_encode]
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    refine ⟨by simp,?_⟩
    rintro ⟨f,_,h⟩
    have ok := (validTape_iff (e j.val) _).mpr ⟨f,h⟩
    exact j.property.symm.trans ok

#print axioms WordTime.acceptTape

end Andreev.Bit
