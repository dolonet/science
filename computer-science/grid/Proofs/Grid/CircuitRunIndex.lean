import Grid.CircuitRunAddress

/-! Output references are packed by the same layout as the gate decoder.
The dynamic multiply/add operations here operate on registered bits. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit

def packWord {w : ℕ} (a b radix : Word w) : Option (Word w) := do
  let v ← radix.mul a
  b.add v

theorem packWord_correct {w : ℕ} (a b radix : Word w)
    (h : b.value+radix.value*a.value < 2^w) :
    packWord a b radix = some (Word.ofNat w (b.value+radix.value*a.value)) := by
  have hc := (Nat.le_add_left (radix.value*a.value) b.value).trans_lt h
  have H := Word.add_exact b (Word.ofNat w (radix.value*a.value)) (by
    simpa only [Word.ofNat_value hc] using h)
  simp only [packWord, Bind.bind, Option.bind, Word.mul_exact radix a hc, H, Word.ofNat_value hc]

theorem packNat {w a b radix : ℕ} (ha : a < 2^w) (hb : b < 2^w) (hr : radix < 2^w)
    (h : b+radix*a < 2^w) :
    packWord (Word.ofNat w a) (Word.ofNat w b) (Word.ofNat w radix) =
      some (Word.ofNat w (b+radix*a)) := by
  simpa only [Word.ofNat_value ha, Word.ofNat_value hb, Word.ofNat_value hr] using
    packWord_correct (Word.ofNat w a) (Word.ofNat w b) (Word.ofNat w radix)
      (by simpa only [Word.ofNat_value ha, Word.ofNat_value hb, Word.ofNat_value hr] using h)

def indexOfWord {w : ℕ} (m : ℕ) (u : Word w) : Option (Fin m) :=
  if h : u.value < m then some ⟨u.value,h⟩ else none

theorem indexOfWord_correct {m w : ℕ} (i : Fin m) (h : i.val < 2^w) :
    indexOfWord m (Word.ofNat w i.val) = some i := by
  cases i with
  | mk i hi =>
    simp [indexOfWord, Word.ofNat_value h, hi]

def bodyWord {S B T : ℕ} (w : ℕ) (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) : Option (Word w) := do
  let i ← packWord (Word.ofNat w t.val) (Word.ofNat w p.val) (Word.ofNat w B)
  let i ← packWord i (Word.ofNat w a.val) (Word.ofNat w S)
  let i ← packWord i (Word.ofNat w k.val) (Word.ofNat w (slots S))
  (Word.ofNat w 2).add i

theorem bodyWord_correct {S B T w : ℕ} (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) (h : gateCount S B T+4 < 2^w) :
    bodyWord w t p a k = some (Word.ofNat w (bodyId t p a k).val) := by
  have hS := Nat.zero_lt_of_lt a.isLt
  have hB := Nat.zero_lt_of_lt p.isLt
  have hl (x : ℕ) (hx : x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) := (layout_words hS hB x hx).trans_lt h
  have hT := hl (T+1) (by simp)
  have hS' := hl S (by simp)
  have hB' := hl B (by simp)
  have hK := hl (slots S) (by simp)
  let x := p.val+B*t.val
  let y := a.val+S*x
  let z := k.val+(slots S)*y
  have he : (bodyId t p a k).val = 2+z := by
    change 2+(k.val+(slots S)*a.val+(S*slots S)*p.val+(B*(S*slots S))*t.val) = _
    dsimp only [z,y,x]
    ring
  have hz : z < 2^w := (Nat.le_add_left ..).trans_lt (he ▸ (bodyId t p a k).isLt.trans
    (hl (gateCount S B T) (by simp)))
  have hy : y < 2^w := (Nat.le_mul_of_pos_left y (Nat.zero_lt_of_lt k.isLt)).trans_lt
    ((Nat.le_add_left ((slots S)*y) k.val).trans_lt hz)
  have hx : x < 2^w := (Nat.le_mul_of_pos_left x hS).trans_lt
    ((Nat.le_add_left (S*x) a.val).trans_lt hy)
  have ha := a.isLt.trans hS'
  have hp := p.isLt.trans hB'
  have hk := k.isLt.trans hK
  have ht := t.isLt.trans hT
  have hlast : 2+z < 2^w := he ▸ (bodyId t p a k).isLt.trans (hl (gateCount S B T) (by simp))
  change (packWord (Word.ofNat w t.val) (Word.ofNat w p.val) (Word.ofNat w B)).bind
    (fun j => (packWord j (Word.ofNat w a.val) (Word.ofNat w S)).bind
      (fun j => (packWord j (Word.ofNat w k.val) (Word.ofNat w (slots S))).bind
        (fun j => (Word.ofNat w 2).add j))) = _
  rw [packNat ht hp hB' hx, Option.some_bind, packNat hx ha hS' hy, Option.some_bind,
    packNat hy hk hK hz, Option.some_bind, add_ofNat hlast, he]

def resolve {S B T : ℕ} (w : ℕ) : Address S B T → Option (Fin (gateCount S B T))
  | .inl b => some (constId b)
  | .inr (.inl (t,p,a,k)) => (bodyWord w t p a k).bind (indexOfWord _)
  | .inr (.inr j) => ((Word.ofNat w (2+bodySize S B T)).add (Word.ofNat w j.val)).bind (indexOfWord _)

theorem resolve_correct {S B T w : ℕ} (address : Address S B T)
    (h : gateCount S B T+4 < 2^w) :
    resolve w address = some (addrIndex S B T address) := by
  rcases address with b | ⟨t,p,a,k⟩ | j
  · rfl
  · have hb : (bodyId t p a k).val < 2^w :=
      (bodyId t p a k).isLt.trans ((Nat.le_add_right ..).trans_lt h)
    change (bodyWord w t p a k).bind _ = some (bodyId t p a k)
    rw [bodyWord_correct t p a k h, Option.some_bind, indexOfWord_correct _ hb]
  · have hj : (outId (T := T) j).val < 2^w :=
      (outId (T := T) j).isLt.trans ((Nat.le_add_right ..).trans_lt h)
    have he : 2+bodySize S B T+j.val = (outId (T := T) j).val := by
      change 2+bodySize S B T+j.val = 2+(bodySize S B T+j.val)
      omega
    change ((Word.ofNat w (2+bodySize S B T)).add (Word.ofNat w j.val)).bind _ =
      some (outId j)
    rw [add_ofNat (he.symm ▸ hj), Option.some_bind, he, indexOfWord_correct _ hj]

end Grid.CircuitRun
