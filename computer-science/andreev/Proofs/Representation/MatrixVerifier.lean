import MatrixLanguage

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {r : I → RawMatrix} {k : ℕ → ℕ} {nz : I → Bool} {w : I → List Bool}

theorem MatrixCost.accept (h : MatrixCost x r)
    (cap : WordTime marks (fun q => marks (k q)))
    (mode : WordTime x (fun i => [nz i]))
    (bits : WordTime x w) :
    WordTime x (fun i => [truthBit ((r i).accept k (nz i) (w i))]) := by
  refine h.valid.cases ?_ ?_
  · let J := {i : I // truthBit (r i).valid = true}
    let s (j : J) := j.val
    have hex (j : J) : (r (s j)).valid := (truthBit_iff _).mp j.property
    unfold RawMatrix.valid at hex
    choose t ht hi using hex
    letI : ∀ j, Fact (Irreducible (t j).f) := fun j => ⟨hi j⟩
    have data : MatrixCost (fun j => x (s j)) (fun j => (t j).raw) :=
      (funext ht).symm ▸ h.reindex s
    have size := data.order
    have bound := size.trans (cap.reindex (fun j => Q (t j).f))
    have step := PolyCost.acceptTape (fun j => (t j).hm) data.modulus data.base
      data.degree size bound (M := fun j => (t j).M) data.cells (mode.reindex s) (bits.reindex s)
    refine step.congr (fun _ => rfl) ?_
    intro j
    rw [← ht j,MatrixData.raw_accept]
    rfl
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    exact ⟨by simp,fun hw => j.property.symm.trans ((truthBit_iff _).mpr (RawMatrix.accept_valid hw))⟩

abbrev MatrixAlphabet := (Unit ⊕ Unit) ⊕ Bool ⊕ Bool

def RawMatrix.word (r : RawMatrix) : List MatrixAlphabet :=
  wordPair (wordPair (marks r.p) (marks r.d)) (wordPair r.lower r.cells)

theorem RawMatrix.cost : MatrixCost RawMatrix.word id := by
  have data := WordTime.self RawMatrix.word
  unfold RawMatrix.word at data
  exact ⟨data.left.left,data.left.right,data.right.left,data.right.right⟩

/-- A fixed machine for each computable cap function. The four input
parts can be arbitrary, as can the proposed certificate. -/
theorem matrix_verifier (cap : WordTime marks (fun q => marks (k q))) :
    WordTime (fun t : RawMatrix × Bool × List Bool =>
        wordPair t.1.word (wordPair [t.2.1] t.2.2))
      (fun t => [truthBit (t.1.accept k t.2.1 t.2.2)]) := by
  let T := RawMatrix × Bool × List Bool
  let r (t : T) := t.1
  let data (t : T) := wordPair [t.2.1] t.2.2
  have left := WordTime.fst (fun t => (r t).word) data
  have right := WordTime.snd (fun t => (r t).word) data
  have h := RawMatrix.cost.reindex r
  exact MatrixCost.accept
    ⟨left.trans h.base,left.trans h.degree,left.trans h.lower,left.trans h.cells⟩
    cap right.left right.right

#print axioms MatrixCost.accept
#print axioms RawMatrix.word
#print axioms RawMatrix.cost
#print axioms matrix_verifier

end Andreev.Bit
