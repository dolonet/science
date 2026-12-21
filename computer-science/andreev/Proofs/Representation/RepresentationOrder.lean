import AutoInverse
import OrderBound
import BuildLength

namespace Andreev.Bit

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {I : Type*}

noncomputable def BuildInput.output (i : BuildInput) (w : i.Table) :=
  wordPair (List.ofFn (entries (index i.f i.monic) w))
    (wordPair (numericTable (i.descriptor w).spec.addr)
      (wordPair (i.listBits w false) (i.listBits w true)))

/-- The three time bounds use the field order. The two maps take just
the construction input and the input to that map. -/
structure RepresentationOrder (s : I → BuildInput) (w : ∀ i, (s i).Table) : Prop where
  table : OrderTime (fun i => Q (s i).f) (fun i => (s i).word)
    (fun i => (s i).output (w i))
  forward : OrderTime (fun z : Accepting s => Q (s z.1).f)
    (fun z => wordPair (s z.1).word (List.ofFn z.2.val))
    (fun z => bitTape (index (s z.1).f (s z.1).monic) (forwardPoly (w z.1) z.2))
  inverse : OrderTime (fun z : Fitting s w => Q (s z.1).f)
    (fun z => wordPair (s z.1).word (bitTape (index (s z.1).f (s z.1).monic) z.2.val))
    (fun z => List.ofFn ((w z.1).equiv z.2).val)

theorem RepresentationTime.order {s : I → BuildInput} {w : ∀ i, (s i).Table}
    (h : RepresentationTime s w) : RepresentationOrder s w := by
  refine ⟨?_, h.forward.orderTime 21 ?_, h.inverse.orderTime 21 ?_⟩
  · exact (h.cells.pair (h.addresses.pair ((h.lists false).pair (h.lists true)))).orderTime
      20 (fun i => (s i).word_length)
  · intro z
    rw [wordPair_length, List.length_ofFn]
    have hn := (s z.1).inputs_le
    have pos := (s z.1).below
    have length := (s z.1).word_length
    have le : Q (s z.1).f ≤ Q (s z.1).f ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt pos)
    omega
  · intro z
    rw [wordPair_length, bitTape_length]
    have length := (s z.1).word_length
    have le := Nat.mul_le_mul_right (Q (s z.1).f) (Nat.succ_le_of_lt (s z.1).below)
    rw [← pow_two, Nat.succ_eq_add_one] at le
    omega

theorem RepresentationTime.build {w : Construction}
    (h : RepresentationTime (fun i : BuildInput => i) w) : BuildTime w :=
  ⟨h.cells, h.forward⟩

theorem large_order :
    ∃ w : ∀ i : {i : BuildInput // 5 ≤ i.p}, i.val.Table,
      RepresentationOrder Subtype.val w := by
  obtain ⟨w, h⟩ := large_representation
  exact ⟨w, h.order⟩

#print axioms BuildInput.output
#print axioms RepresentationOrder
#print axioms RepresentationTime.order
#print axioms RepresentationTime.build
#print axioms large_order

end Andreev.Bit
