import Grid.RSpacePathPacketExact

/-! A capped packet read keeps the literal suffix after the budget
boundary, even when the caller supplied additional bits. -/
namespace Grid.Register.RSpace
open Closed Closed.Code Closed.Register CircuitTape
namespace PacketSlots
variable {r : ℕ} (p : PacketSlots r)

theorem packetCycle_frame (input : Tape) (w n : ℕ) (s tail : Bits) (v : Values r) (hv : Fits v w)
    (hn : v p.remaining = n) (hb : s.length ≤ v p.budget) (htail : tail = [] ∨ s.length = v p.budget) (ha : v p.value < v p.power)
    (hp : v p.power*2^n < 2^w) (hl : v p.length+n < 2^w) :
    ∃ u : Values r, Fits u w ∧ p.PacketResult v u (s.take n) ∧
      Choice.Eval p.packetCycle (p.active input w v) (s++tail) (p.active input w u) (s.drop n++tail) := by
  induction n generalizing s v with
  | zero =>
    exact ⟨v,hv,by simp [PacketResult,hn,littleValue],
      .stop (by rw [p.test_remaining input w v hv,hn]; decide)⟩
  | succ n ih =>
    have ht : (Closed.Test.not (.endmark (.work p.remaining))).eval (p.active input w v) = true := by
      rw [p.test_remaining input w v hv,hn]; simp
    cases s with
    | nil =>
      let u := Function.update v p.remaining 0
      have hu : Fits u w := updates_fit hv _ _ (Nat.two_pow_pos w)
      have hn' : u p.remaining = 0 := Function.update_same ..
      have hbudget : Choice.Eval p.budgetReady (bank input w v) tail (bank input w u) tail := by
        rcases htail with rfl|hs
        · exact p.budgetReady_eof input w v hv
        · exact p.budgetReady_zero input w v hv hs.symm tail
      refine ⟨u,hu,?_, .again ht (.seq (.det (p.restore input w v))
        (.seq hbudget (.det (p.focus input w u)))) ?_⟩
      · refine ⟨hn',?_,?_,?_,?_,?_⟩
        · simp [u,littleValue,remaining,value]
        · simp [u,remaining,power]
        · simp [u,remaining,length]
        · simp [u,remaining,budget]
        · exact fun j hj => Function.update_noteq (hj 4) _ _
      · exact .stop (by rw [p.test_remaining input w u hu,hn']; decide)
    | cons b s =>
      let mid := p.appendState v b
      have H : 2*v p.power < 2^w := by
        rw [pow_succ] at hp
        exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)).trans_lt (by
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hp)
      have H' : v p.value+v p.power*b.toNat < 2*v p.power := by
        have he : v p.power*b.toNat ≤ v p.power := by cases b <;> simp
        omega
      have hlen : v p.length+1 < 2^w := by omega
      have hf := p.appendState_fits v b w hv (H'.trans H) H hlen
      have hmid : mid p.remaining = n := by simp [mid,appendState,remaining,budget,hn]
      have hbudget : mid p.budget = v p.budget-1 := Function.update_same ..
      have hvalue : mid p.value = v p.value+v p.power*b.toNat := by
        simp [mid,appendState,value,power,scratch,length,remaining,budget]
      have hpower : mid p.power = 2*v p.power := by
        simp [mid,appendState,power,scratch,length,remaining,budget]
      have hlength : mid p.length = v p.length+1 := by
        simp [mid,appendState,length,remaining,budget]
      have hb' : s.length ≤ mid p.budget := by rw [hbudget]; simp only [List.length_cons] at hb; omega
      have hA : mid p.value < mid p.power := by rwa [hvalue,hpower]
      have hP : mid p.power*2^n < 2^w := by
        rw [hpower,pow_succ] at *
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp
      have hL : mid p.length+n < 2^w := by rw [hlength]; omega
      have htail' : tail = [] ∨ s.length = mid p.budget := by
        rcases htail with h|h
        · exact Or.inl h
        · exact Or.inr (by rw [hbudget]; simp only [List.length_cons] at h; omega)
      obtain ⟨u,hu,⟨hr,he,hp',hl',hb',hu'⟩,E⟩ := ih s mid hf hmid hb' htail' hA hP hL
      have hbpos : 0 < v p.budget := by simp only [List.length_cons] at hb; omega
      have T := p.budgetReady_bit input w v b (s++tail) hv hbpos (H'.trans H) H hlen
      refine ⟨u,hu,?_,.again ht (.seq (.det (p.restore input w v))
        (.seq T (.det (p.focus input w mid)))) E⟩
      simp only [PacketResult,List.take_succ_cons]
      refine ⟨hr,?_,?_,?_,?_,?_⟩
      · rw [he,hvalue,hpower,littleValue]; ring
      · rw [hp',hpower,List.length_cons,pow_succ]; ring
      · rw [hl',hlength,List.length_cons]; omega
      · rw [hb',hbudget,List.length_cons]; omega
      · exact fun j hj => (hu' j hj).trans (p.appendState_others v b j hj)

theorem readPacket_frame (input : Tape) (w n : ℕ) (s tail : Bits) (v : Values r) (hv : Fits v w)
    (hn : v p.remaining = n) (hb : s.length ≤ v p.budget) (htail : tail = [] ∨ s.length = v p.budget) (ha : v p.value < v p.power)
    (hp : v p.power*2^n < 2^w) (hl : v p.length+n < 2^w) :
    ∃ u : Values r, Fits u w ∧ p.PacketResult v u (s.take n) ∧
      Choice.Eval p.readPacket (bank input w v) (s++tail) (bank input w u) (s.drop n++tail) := by
  obtain ⟨u,hu,h,E⟩ := p.packetCycle_frame input w n s tail v hv hn hb htail ha hp hl
  exact ⟨u,hu,h,.seq (.det (p.focus input w v)) (.seq E (.det (p.restore input w u)))⟩

end PacketSlots
end Grid.Register.RSpace
