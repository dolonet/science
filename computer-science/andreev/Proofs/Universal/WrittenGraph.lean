import WritePanel

namespace Andreev.Bit

variable {s d : ℕ}

private theorem child_parentPort {h v : ℕ} (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) :
    (parentPort ht vt b j).child (Nat.zero_lt_succ h)
        (decide ((parentPort ht vt b j).j % 2 = 1)) = childPort ht vt b j := by
  apply Lane.ext
  · simp [Lane.child, parentPort, childPort, atLane]
  · change 2 * v + (decide ((2 * j.val + b.toNat) % 2 = 1)).toNat = portPath v b
    have parity : decide ((2 * j.val + b.toNat) % 2 = 1) = b := by
      cases b
      · exact decide_eq_false (by change ¬ (2 * j.val + 0) % 2 = 1; omega)
      · exact decide_eq_true (by change (2 * j.val + 1) % 2 = 1; omega)
    rw [parity]
    rfl
  · change (2 * j.val + b.toNat) / 2 = j.val
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

private theorem graph_eq {P Q : PortNetwork}
    (ret : P.ret = Q.ret) (send : P.send = Q.send)
    (up : P.up = Q.up) (down : P.down = Q.down) : P = Q := by
  cases P
  cases Q
  cases ret
  cases send
  cases up
  cases down
  rfl

theorem writePanel_graph (σ : Setting s d) :
    ((writePanel σ).program s).graph = (decodeProgram σ).graph := by
  apply graph_eq
  · funext h v j
    by_cases ok : h ≤ d ∧ v < 2^(d-h)
    · simp [Panel.program, decodeProgram, ok, writePanel_code, atLane]
    · simp [Panel.program, decodeProgram, ok]
  · funext h v b j
    by_cases ok : h+1 ≤ d ∧ v < 2^(d-(h+1))
    · have ok' : h < d ∧ v < 2^(d-(h+1)) := ⟨ok.1, ok.2⟩
      have positive : 0 < (parentPort ok.1 ok.2 b j).h := Nat.zero_lt_succ h
      simp only [Panel.program, decodeProgram, dif_pos ok, dif_pos ok', writePanel_code,
        if_true, sendDigit, dif_pos positive, child_parentPort]
      rfl
    · have ok' : ¬ (h < d ∧ v < 2^(d-(h+1))) := ok
      simp [Panel.program, decodeProgram, ok, ok']
  · funext h v b j
    simp [Panel.program, Panel.invert, writePanel, decodeProgram]
  · funext h v b j
    simp [Panel.program, Panel.invert, writePanel, decodeProgram]

end Andreev.Bit

#print axioms Andreev.Bit.writePanel_graph
