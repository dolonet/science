import Grid.ClosedWidthPaint
import Grid.ClosedRegisterModel

/-! The ruler's length is the bit length of the positive source
register. Its numeric bank value is exactly the corresponding mask. -/
namespace Grid.Closed.Register
open Code Macro CircuitTape

private theorem little_high (bits : List Bool) :
    littleValue (bits++[true]) = littleValue bits+2^bits.length := by
  induction bits with
  | nil => rfl
  | cons b t ih =>
    change b.toNat+2*littleValue (t++[true]) = b.toNat+2*littleValue t+2^(t.length+1)
    rw [ih,pow_succ]
    omega

private theorem width_bounds (n : ℕ) (hn : 0 < n) :
    0 < n.size ∧ 2^(n.size-1) ≤ n ∧ n < 2^(n.size-1+1) := by
  have hp := Nat.size_pos.mpr hn
  have he : n.size-1+1 = n.size := by omega
  refine ⟨hp,?_,he.symm ▸ Nat.lt_size_self n⟩
  by_contra hb
  have H := Nat.size_le.mpr (show n < 2^(n.size-1) by omega)
  omega

theorem digits_split (n w : ℕ) (hn : 0 < n) (hf : n < 2^w) :
    let k := n.size-1
    let l := digits k (n-2^k)
    digits w n = l++true::List.replicate (w-n.size) false := by
  let k := n.size-1
  let low := digits k (n-2^k)
  obtain ⟨hp,hl,hh⟩ := width_bounds n hn
  have hw : n.size ≤ w := Nat.size_le.mpr hf
  have hL : low.length = k := digits_length ..
  have hfit : n-2^k < 2^k := by rw [pow_succ] at hh; dsimp [k]; omega
  have hV : littleValue low = n-2^k := digits_value _ _ hfit
  have he : low++true::List.replicate (w-n.size) false =
      (low++[true])++List.replicate (w-n.size) false := by simp
  change digits w n = low++true::List.replicate (w-n.size) false
  symm
  apply digits_of_value
  · rw [List.length_append,List.length_cons,List.length_replicate,hL]
    dsimp [k]
    omega
  · rw [he,little_pad,little_high,hV,hL]
    dsimp [k]
    omega

theorem marked_width_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {i j : Fin r} (hne : i ≠ j) (hp : 0 < v i) :
    Changes (markWidth i j) input w v [] (Function.update v j (2^(v i).size-1)) := by
  let k := (v i).size
  let low := digits (k-1) (v i-2^(k-1))
  have hk : k ≤ w := Nat.size_le.mpr (hv i)
  have hc : 0 < k := Nat.size_pos.mpr hp
  have hs : digits w (v i) = low++true::List.replicate (w-k) false := digits_split (v i) w hp (hv i)
  have hl : low.length+1 = k := by rw [digits_length]; omega
  have hh : (digits w (v j)).length = low.length+1+(w-k) := by rw [digits_length,hl]; omega
  have he := markWidth_eval (bank input w v) hne low (digits w (v j)) (w-k) hh
  have hMask : List.replicate k true ++ List.replicate (w-k) false = digits w (2^k-1) := by
    apply digits_of_value
    · simp only [List.length_append,List.length_replicate]; omega
    · rw [little_pad]
      have h := all_true_value k
      omega
  rwa [← hs,hl,hMask,setWord_eq (bank_AtWord input w v i),setWord_eq (bank_AtWord input w v j),bank_set] at he

theorem count_marks_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {i j : Fin r} (hne : i ≠ j) (n : ℕ) (hN : n < 2^w) (hW : n ≤ w) (hm : v i = 2^n-1) :
    Changes (countRuler i j) input w v [] (Function.update v j n) := by
  let tail := List.replicate (w-n) false
  have ht : tail.headD false = false := by
    change (List.replicate (w-n) false).headD false = false
    cases w-n <;> rfl
  have hMask : List.replicate n true ++ tail = digits w (v i) := by
    apply digits_of_value
    · simp only [List.length_append,List.length_replicate,tail]; omega
    · change littleValue (List.replicate n true ++ List.replicate (w-n) false) = v i
      rw [little_pad,hm]
      have h := all_true_value n
      omega
  have he := countRuler_eval input w v hv hne n hN tail ht
  rw [hMask] at he
  change Eval _ ((bank input w v).setHead (.work i) _) [] ((bank input w _).setHead (.work i) _) at he
  have hh : (bank input w (Function.update v j n)).setHead (.work i) (.start (digits w (v i))) =
      bank input w (Function.update v j n) := by
    simpa only [Function.update_noteq hne] using setWord_eq (bank_AtWord input w (Function.update v j n) i)
  rwa [setWord_eq (bank_AtWord input w v i),hh] at he

end Grid.Closed.Register
