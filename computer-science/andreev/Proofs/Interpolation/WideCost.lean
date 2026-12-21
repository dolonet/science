import WideEncode
import WideDecode

namespace Andreev.Bit.WideInput

open Andreev.Network DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → WideInput} {w : ∀ i, (s i).Table}

theorem Timed.cost (t : Timed x s w) (env : WordTime x (fun i => (s i).word))
    (length : ∀ i, (x i).length ≤ 22 * (Q (s i).a.f)^2) :
    Cost x s w := by
  refine ⟨?_, t.forward.orderTime 23 ?_, (t.inverse env).orderTime 23 ?_⟩
  · exact (t.cells.pair (t.addresses.pair ((t.lists false).pair (t.lists true)))).orderTime
      22 length
  · intro z
    rw [wordPair_length, List.length_ofFn]
    have hn := (s z.1).a.inputs_le
    have := length z.1
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (Q (s z.1).a.f)
    omega
  · intro z
    rw [wordPair_length, bitTape_length]
    have := length z.1
    have le := Nat.mul_le_mul_right (Q (s z.1).a.f) (Nat.succ_le_of_lt (s z.1).below)
    rw [← pow_two, Nat.succ_eq_add_one] at le
    omega

theorem Advised.solve (h : Advised s) :
    ∃ (U : ∀ i, Finset (AdjoinRoot (s i).a.f)) (w : ∀ i, (s i).Table),
      Timed (fun i => (s i).supplied (U i)) s w ∧
      Cost (fun i => (s i).supplied (U i)) s w := by
  obtain ⟨U, r, hr⟩ := h
  have env : WordTime (fun i => (s i).supplied (U i)) (fun i => (s i).word) :=
    WordTime.fst _ (fun i => rowMask (s i).a.number (U i))
  obtain ⟨w, t⟩ := timed_of_graph (s := s) env hr
  exact ⟨U,w,t,t.cost env (fun i => (s i).supplied_length _)⟩

theorem Built.solve (h : Built s) :
    ∃ w : ∀ i, (s i).Table,
      Timed (fun i => (s i).word) s w ∧ Cost (fun i => (s i).word) s w := by
  obtain ⟨r, hr⟩ := h
  have env := WordTime.self (fun i => (s i).word)
  obtain ⟨w, t⟩ := timed_of_graph (s := s) env hr
  exact ⟨w,t,t.cost env fun i => (s i).word_length.trans (Nat.mul_le_mul_right _ (by decide))⟩

#print axioms Timed.cost
#print axioms Advised.solve
#print axioms Built.solve

end Andreev.Bit.WideInput
