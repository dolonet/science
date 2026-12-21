import TapeSpec
import HornerTime
import WordCompare

namespace Andreev.Bit

open Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {q k : I → ℕ} {K : I → Type} [∀ t, Field (K t)]
  {M : ∀ t, Fin (q t*q t) → Bool} {nz : I → Bool}

theorem WordTime.fitsMatrix (e : ∀ t, Fin (q t) ≃ K t) (f : ∀ t, BoundedPolynomial (K t) (k t))
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (matrix : WordTime x (fun t => List.ofFn (M t)))
    (bits : WordTime x (fun t => bitTape (e t) (f t))) :
    WordTime x (fun t => [truthBit (FitsMatrix (e t) (M t) (f t))]) := by
  let cell (t : I) (i : Fin (q t)) :=
    finProdFinEquiv (i,(e t).symm ((f t).val.eval (e t i)))
  refine (WordTime.allFin (fun t i => M t (cell t i)) width ?_).congr (fun _ => rfl) ?_
  · let J := (t : I) × Fin (q t)
    let env (j : J) := x j.1
    let pos (j : J) := marks j.2.val
    let r (j : J) := j.1
    have old := WordTime.fst env pos
    have idx := WordTime.snd env pos
    have size := old.trans (width.reindex r)
    have col := WordTime.hornerEval (fun j => e (r j)) (fun j => f (r j))
      (fun j => e (r j) j.2) size (old.trans (degree.reindex r))
      (old.trans (zero.reindex r)) (old.trans (addTable.reindex r))
      (old.trans (mulTable.reindex r)) (old.trans (bits.reindex r))
      (idx.congr (fun _ => rfl) (by intro j; rw [Equiv.symm_apply_apply]))
    exact WordTime.ofFn (fun j => M (r j)) (fun j => cell (r j) j.2)
      (old.trans (matrix.reindex r)) (col.add (size.mul idx))
  · intro t
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp [FitsMatrix,cell]

theorem WordTime.eligible (e : ∀ t, Fin (q t) ≃ K t) (f : ∀ t, BoundedPolynomial (K t) (k t))
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (matrix : WordTime x (fun t => List.ofFn (M t)))
    (mode : WordTime x (fun t => [nz t]))
    (bits : WordTime x (fun t => bitTape (e t) (f t))) :
    WordTime x (fun t => [truthBit (Eligible (e t) (M t) (nz t) (f t))]) := by
  let z (t : I) : BoundedPolynomial (K t) (k t) := ⟨0,by simp⟩
  let entries (t : I) (_ : Fin (k t+1)) := (e t).symm 0
  have empty : WordTime x (fun t => bitTape (e t) (z t)) := by
    refine (WordTime.arrayBuild entries (degree.add (WordTime.fixed x (marks 1)))
      width ?_).congr (fun _ => rfl) ?_
    · let J := (t : I) × Fin (k t+1)
      exact (WordTime.fst (fun j : J => x j.1) (fun j => marks j.2.val)).trans
        (zero.reindex Sigma.fst)
    · intro t
      simp [entries, bitTape, numericTable, unaryBits, Function.uncurry, z]
  have allowed := mode.two (bits.listEq empty) (fun b a => !(b && a))
  have fits := WordTime.fitsMatrix e f width degree zero addTable mulTable matrix bits
  refine (fits.two allowed (· && ·)).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  have eq : bitTape (e t) (f t) = bitTape (e t) (z t) ↔ (f t).val = 0 :=
    (bitTape_injective (e t)).eq_iff.trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  cases h : nz t <;> simp [h, Eligible, eq]

#print axioms WordTime.fitsMatrix
#print axioms WordTime.eligible

end Andreev.Bit
