import ExtensionOps
import PresentationWord

namespace Andreev.Bit

open DG285.Membership.FieldInput

/-- A single machine for all finite fields in the polynomial presentation.
The tape length and degree cap determine the order. The modulus supplies
the arithmetic. The data addresses and true-list bits are given. -/
theorem presentedReadout :
    WordTime presentationInput (fun t => t.1.spec.answers t.2) := by
  let embed (t : PresentedInstance) : ReadInstance := ⟨t.1.spec,t.2⟩
  let p (t : PresentedInstance) := t.1.p
  let f (t : PresentedInstance) := t.1.modulus
  letI : ∀ t, Fact (p t).Prime := fun t => t.1.hp
  have hm (t : PresentedInstance) : (f t).Monic := t.1.monic
  have data := WordTime.self presentationInput
  unfold presentationInput at data
  have base : WordTime presentationInput (fun t => marks (p t)) := data.left.left
  have degree : WordTime presentationInput (fun t => marks (f t).natDegree) :=
    data.left.right.left
  have lower := data.left.right.right
  have kn := data.right.left
  have coeff := data.right.right.right
  have width := kn.left.add (WordTime.fixed _ (marks 1))
  have volume := coeff.trans (WordTime.length _)
  have size : WordTime presentationInput (fun t => marks (Q (f t))) := by
    refine (volume.div width).congr (fun _ => rfl) ?_
    intro t
    rw [ReadSpec.coefficients, bitTape_length]
    exact congrArg marks (Nat.mul_div_cancel_left _ (Nat.succ_pos _))
  have hf := PolyCost.ofMonic hm base degree lower
  have ops := WordTime.extensionOps hm hf base degree size
  have zero := WordTime.fixed presentationInput (marks 0)
  have tables := (zero.pair ops).pair data.right.right.left
  have input := ((size.pair kn).pair tables).pair coeff
  refine WordTime.trans (y := fun t => readInput (embed t)) ?_ (uniformReadout.reindex embed)
  refine input.congr (fun _ => rfl) ?_
  intro t
  dsimp only [readInput, ReadSpec.params, embed, PresentedRead.spec]
  rw [index_zero]

#print axioms presentedReadout

end Andreev.Bit
