import SwitchRows
import BitPieces
import SwitchInput

namespace Andreev.Bit

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {w : Construction}

abbrev SwitchFit (a : Construction) :=
  (i : SwitchInput) × (u : Fin i.b → Bool) ×
    {f : BoundedPolynomial (AdjoinRoot i.f) i.k //
      ∀ x, ((a i.base).programmed u).matrix x (f.val.eval x) = true}

noncomputable def SwitchFit.word (z : SwitchFit w) :=
  wordPair z.1.word (wordPair (List.ofFn z.2.1)
    (bitTape (index z.1.f z.1.monic) z.2.2.val))

theorem SwitchFit.word_length (z : SwitchFit w) : z.word.length ≤ 23 * (Q z.1.f)^2 := by
  have hw := z.1.word_length
  have hi := z.1.input_length
  have hp : Q z.1.f ≤ (Q z.1.f)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt z.1.base.below)
  have hk : z.1.k + 1 ≤ Q z.1.f := Nat.succ_le_of_lt z.1.base.below
  have hj := Nat.mul_le_mul_right (Q z.1.f) hk
  rw [← pow_two] at hj
  simp only [word, wordPair_length, List.length_ofFn, bitTape_length]
  omega

theorem RepresentationTime.switchTable (h : RepresentationTime id w) :
    WordTime SwitchInput.word (fun i => i.base.output (w i.base)) := by
  have build := h.cells.pair (h.addresses.pair ((h.lists false).pair (h.lists true)))
  exact (WordTime.self SwitchInput.word).left.trans (build.reindex SwitchInput.base)

theorem RepresentationTime.switchForward (h : RepresentationTime id w) :
    WordTime SwitchAccept.word (fun z => bitTape (index z.1.f z.1.monic)
      (forwardPoly ((w z.1.base).programmed z.2.1) z.2.2)) := by
  let t (z : SwitchAccept) : Accepting (id : BuildInput → BuildInput) :=
    ⟨z.1.base, Fin.append z.2.1 z.2.2.val, z.2.2.property⟩
  have wd := WordTime.self SwitchAccept.word
  have bits := WordTime.finAppend (fun z : SwitchAccept => z.2.1)
    (fun z => z.2.2.val) wd.right.left wd.right.right
  exact (wd.left.left.pair bits).trans (h.forward.reindex t)

theorem RepresentationTime.switchInverse (h : RepresentationTime id w) :
    WordTime (@SwitchFit.word w) (fun z =>
      List.ofFn (((w z.1.base).programmed z.2.1).equiv z.2.2).val) := by
  let t (z : SwitchFit w) : Fitting id w :=
    ⟨z.1.base, z.2.2.val, fun x =>
      (((w z.1.base).programmed_matrix z.2.1 x _).mp (z.2.2.property x)).1⟩
  have wd := WordTime.self (@SwitchFit.word w)
  have bits := (wd.left.left.pair wd.right.right).trans (h.inverse.reindex t)
  exact WordTime.finSuffix (b := fun z : SwitchFit w => z.1.b) (s := fun z => z.1.s)
    (fun z => ((w z.1.base).equiv (t z).2).val) bits wd.left.right.left wd.left.right.right

#print axioms SwitchFit.word_length
#print axioms RepresentationTime.switchTable
#print axioms RepresentationTime.switchForward
#print axioms RepresentationTime.switchInverse

end Andreev.Bit
