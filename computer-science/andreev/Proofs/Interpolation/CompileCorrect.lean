import EncodeSetting

namespace Andreev.Bit

open Andreev.Network

private theorem portPath_parent (v : ℕ) (b : Bool) : portPath v b / 2 = v := by
  cases b
  · change (2 * v + 0) / 2 = v
    omega
  · change (2 * v + 1) / 2 = v
    omega

private theorem portPath_bit (v : ℕ) (b : Bool) : decide (portPath v b % 2 = 1) = b := by
  cases b
  · change decide ((2 * v + 0) % 2 = 1) = false
    rw [decide_eq_false_iff_not]
    omega
  · change decide ((2 * v + 1) % 2 = 1) = true
    rw [decide_eq_true_eq]
    omega

theorem compileBits_correct {s d n m : ℕ} (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    (decodeProgram (compileBits d C hm)).accepts big x ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  let u := directProgram d C hm
  change (decodeProgram (u.pack d)).accepts big x ↔ _
  refine (RootProgram.local_iff (w := u) big x ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (directProgram_correct C hm hn big x)
  · intro h height v valid j
    simp [decodeProgram, height, valid, RootProgram.pack_ret, PortNetwork.retAt, Lane.index]
  · intro h above v valid b j
    simp [decodeProgram, above, valid, RootProgram.pack_send, PortNetwork.sendAt,
      Lane.index, portPath_parent, portPath_bit]
  · rfl
  · rfl
  · intro r valid
    funext a b
    simp [decodeProgram, valid, RootProgram.pack_slot, RootProgram.digit]
  · rfl
  · funext a
    simp [decodeProgram, RootProgram.pack_slot, RootProgram.digit]

#print axioms compileBits_correct

end Andreev.Bit
