import GridLength
import GridWords
import GridForward

namespace Andreev.Bit

open Andreev.Lines DG285.Plane DG285.Membership.FieldInput

attribute [local instance] GridInput.fieldFin

theorem GridInput.cost {F : GridInput → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    {f : ∀ i, Numbering (F i)} {t : ∀ i, Tower (F i) (AdjoinRoot i.f)}
    {u : ∀ i, Scheme (F i) i.s} {g : ∀ i, KeptGrid (t i) (u i) i.k}
    {w : ∀ i : GridInput, i.Table} (h : GridTime GridInput.word f GridInput.number g)
    (card : ∀ i, Fintype.card (F i) = i.P)
    (spec : ∀ i, GridSpec (g i) i.padded (w i)) :
    GridInput.Cost w := by
  have out := h.output GridInput.gates spec
  have fw : WordTime
      (fun e : GridInput.Accepted => wordPair e.1.word (List.ofFn e.2.val))
      (fun e => bitTape e.1.number.elem (forwardPoly (w e.1) e.2)) := by
    let r := fun e : GridInput.Accepted => e.1
    have self := WordTime.self (fun e : GridInput.Accepted => wordPair e.1.word (List.ofFn e.2.val))
    exact (h.pull r self.left).forward (GridInput.gates.pull r self.left) (fun e => spec e.1)
      (fun e => by rw [card]; exact e.1.big)
      (fun e => by rw [card_residue]; exact e.1.below) (fun e => e.2) self.right
  refine ⟨(GridInput.write out).orderTime 21 GridInput.word_length, fw.orderTime 22 ?_,
    (GridInput.read out).orderTime 22 ?_⟩
  · intro e
    rw [wordPair_length, List.length_ofFn]
    have hn := e.1.inputs_le
    have := e.1.word_length
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (Q e.1.f)
    omega
  · intro e
    rw [wordPair_length, bitTape_length]
    have bound := Nat.mul_le_mul_right (Q e.1.f) e.1.below
    rw [Nat.succ_eq_add_one] at bound
    have len := e.1.word_length
    change e.1.word.length + (e.1.k + 1) * Q e.1.f ≤ 22 * (Q e.1.f)^2
    rw [pow_two] at len ⊢
    omega

#print axioms GridInput.cost

end Andreev.Bit
