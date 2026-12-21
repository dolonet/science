import PacketTrace

namespace Andreev.Direct

theorem unique_timeline {F A : Type} [Field F] [LinearOrder A] [CharP F 2] {d : ℕ}
    (e : A ↪ F) (hd : 0 < d) (x : Position d → A) (f : Place d → F) :
    (rowAt f ⟨0, by omega⟩ = initialPacket e x ∧ passSteps e hd f) ↔
      f = traceArray e hd x := by
  constructor
  · rintro ⟨first, passes⟩
    have rows (t : ℕ) (ht : t < d^2 + 1) :
        rowAt f ⟨t, ht⟩ = packetTrace e hd x t := by
      induction t with
      | zero => exact first
      | succ t ih =>
        have prev := ih (by omega)
        apply (step_correct e hd t (valueTrace hd x t) _ _ ?_).mp
        · exact passes ⟨t, by omega⟩ ⟨t+1, ht⟩ rfl
        · intro i
          rw [prev]
          exact packet_value e hd x t i
    funext ⟨t, i, b⟩
    exact congrFun (congrFun (rows t.val t.isLt) i) b
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro a b hb
    refine (step_correct e hd a.val (valueTrace hd x a.val) _ _ ?_).mpr ?_
    · exact packet_value e hd x a.val
    · funext i c
      change packetTrace e hd x b.val i c = nextPacket e hd a.val (valueTrace hd x a.val) i c
      rw [hb]
      rfl

#print axioms Andreev.Direct.unique_timeline

end Andreev.Direct
