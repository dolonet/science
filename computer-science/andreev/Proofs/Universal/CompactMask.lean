import CompactPanel

namespace Andreev.Bit.Compact

variable {s d h v : ℕ}

def inner (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth h)) :
    Inner d :=
  (⟨d-(h+1),by omega⟩,⟨blockWord d (h+1) v (j.val / 2),blockWord_lt ht vt _⟩)

def pair (j : Fin (portWidth h)) : Fin 2 := ⟨j.val%2,Nat.mod_lt _ (by decide)⟩

theorem leading_word (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (i : ℕ) :
    leading (d := d) ⟨blockWord d (h+1) v i,blockWord_lt ht vt _⟩ = i%2 := by
  have step := blockWord_child ht v i false
  rw [show false.toNat = 0 by rfl, Nat.add_zero] at step
  unfold leading
  dsimp only
  rw [step, Nat.mul_add_div (by positivity : 0 < (2:ℕ)^d),
    Nat.div_eq_of_lt (blockWord_lt (Nat.le_of_succ_le ht) (portPath_valid ht vt false) _),
    Nat.add_zero]

theorem mask_place (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) (t : Bool) :
    dest s d (.inr (.inl (inner ht vt j,b,pair j,t))) =
      ((parentPort ht vt b j).cell,.inl (b,(childPort ht vt b j).place,t)) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have pos : (2*j.val + b.toNat)/4 = j.val / 2 := by omega
  have pin : 2*(j.val / 2 % 2) + j.val%2 = j.val%4 := by omega
  have hi := leading_word ht vt (j.val/2)
  have carry : d-(h+1)+1=d-h := by omega
  simp only [dest, inner, site, bank, pair, childPin, parentPort, childPort,
    Lane.cell, Lane.place, atLane, pos, hi, pin, carry]

theorem panel_mask (big : 2*s < 2^d) (p : Program s d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool) (j : Fin (portWidth h)) (t : Bool) :
    (panel p).invert ht vt b j t = p (.inr (.inl (inner ht vt j,b,pair j,t))) := by
  have eq := fill_at big p (.inr (.inl (inner ht vt j,b,pair j,t)))
  rw [mask_place] at eq
  exact eq

theorem inner_place (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth (h+1))) (k : Fin 6) :
    dest s d (.inl (inner ht vt (halfIndex (portWidth_succ h) j),k)) =
      ((atLane ht vt j).cell,.inr (.inr (.inl ((atLane ht vt j).place.1,k)))) := by
  simp only [dest, inner, site, bank, halfIndex, Lane.cell, Lane.place, atLane,
    show j.val/2/2=j.val/4 by omega]

theorem panel_inner (big : 2*s < 2^d) (p : Program s d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1))) (t : Bool) :
    (panel p).code (atLane ht vt j) t =
      gateCode (fun k => p (.inl (inner ht vt (halfIndex (portWidth_succ h) j),k)))
        (atLane ht vt j).place.2 t := by
  have eq (k : Fin 6) := fill_at big p (.inl (inner ht vt (halfIndex (portWidth_succ h) j),k))
  have ne : (atLane ht vt j).place.1.val * 64 + (atLane ht vt j).cell.2.val ≠ d := by
    change (d-(h+1))/64*64+(d-(h+1))%64 ≠ d
    omega
  rw [panel_code,control,if_neg ne]
  refine congrArg (fun f => gateCode f _ t) (funext fun k => ?_)
  simpa only [inner_place] using eq k

#print axioms leading_word
#print axioms mask_place
#print axioms panel_mask
#print axioms inner_place
#print axioms panel_inner

end Andreev.Bit.Compact
