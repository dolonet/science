import SwapCompile

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {s d n m : ℕ}

private theorem rootSource_active (x : Fin s → Bool) (R : Fin (portWidth d) → Bool)
    {g f : ℕ → Bool → Bool → Bool}
    (op : ∀ r, s ≤ r → r < 2^d → g r = f r) (j : Fin (portWidth d)) :
    rootSource x g R j = rootSource x f R j := by
  by_cases data : j.val / 4 < s
  · simp only [rootSource, dif_pos data]
  · have block : j.val / 4 < 2^d := by
      have pos := j.isLt
      unfold portWidth at pos
      omega
    simp only [rootSource, dif_neg data, op _ (Nat.le_of_not_gt data) block]

/-- The compact compiler preserves acceptance under the designated root tables
and padding. Unprogrammed tail blocks have a constant-zero output. -/
theorem swap_directProgram_correct
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s) (big : 2*s < 2^d)
    (u : RootProgram s) (x : Fin s → Bool)
    (ret : ∀ h, h ≤ d → ∀ v, v < 2^(d-h) → ∀ j,
      u.graph.ret h v j = (gateUses s (2^d) C hm).chain.compileSwaps.toPort.ret h v j)
    (send : ∀ h, h < d → ∀ v, v < 2^(d-(h+1)) → ∀ b j,
      u.graph.send h v b j = (gateUses s (2^d) C hm).chain.compileSwaps.toPort.send h v b j)
    (up : ∀ h v b j, u.graph.up h v b j = false)
    (down : ∀ h v b j, u.graph.down h v b j = false)
    (op : ∀ r, s ≤ r → r ≤ 2*s → u.op r = topOp s C r)
    (tail : ∀ r, 2*s < r → r < 2^d → u.op r = fun _ _ => false)
    (pad : ∀ i, u.pad i = decide (n ≤ i.val))
    (flip : ∀ i, u.flip i = false) :
    u.accepts big x ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  rw [← directProgram_correct C hm hn big x]
  let p := (gateUses s (2^d) C hm).chain
  have upEq : u.graph.up = p.compileSwaps.toPort.up := by
    funext h v b j
    exact up h v b j
  have downEq : u.graph.down = p.compileSwaps.toPort.down := by
    funext h v b j
    exact down h v b j
  have routes (S : Fin (portWidth d) → Bool) :
      u.graph.route d 0 S = (directProgram d C hm).graph.route d 0 S := by
    funext j
    exact (u.graph.route_local ret send upEq downEq d le_rfl 0 (by simp) S j).trans
      (p.swap_route_eq_network le_rfl 0 S j)
  have read : u.read x = (directProgram d C hm).read x := by
    funext i
    simp [RootProgram.read, directProgram, flip]
  have padEq : u.pad = (directProgram d C hm).pad := funext pad
  have opEq (r : ℕ) (lower : s ≤ r) (upper : r < 2^d) :
      u.op r = (directProgram d C hm).op r := by
    by_cases active : r ≤ 2*s
    · exact op r lower active
    · rw [tail r (Nat.lt_of_not_ge active) upper]
      change _ = topOp s C r
      simp only [topOp, dif_neg (show ¬ (s ≤ r ∧ r-s < m) by omega),
        if_neg (show r ≠ 2*s by omega)]
  have roots (S : Fin (portWidth d) → Bool) :
      RootEq (u.read x) u.op u.graph S ↔
        RootEq ((directProgram d C hm).read x) (directProgram d C hm).op
          (directProgram d C hm).graph S := by
    simp only [RootEq, read, routes, rootSource_active _ _ opEq]
  unfold RootProgram.accepts
  refine and_congr ?_ ?_
  · simp only [roots]
  · rw [read, padEq]

#print axioms swap_directProgram_correct

end Andreev.Bit
