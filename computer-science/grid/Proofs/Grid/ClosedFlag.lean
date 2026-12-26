import Grid.ClosedTimes

/-! Register predicates and their control branches. The flag is the
low bit of a positive-width tape; only one cell is read or written. -/
namespace Grid.Closed.Register
open Code Macro CircuitTape

theorem flag_bit (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) (b : Bool)
    (hw : 0 < w) (hb : v i = b.toNat) : (Test.bit (.work i)).eval (bank input w v) = b := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hw)
  change (Tape.start (digits (1+w) (v i))).bit = b
  rw [Nat.add_comm 1 w,digits,range_succ_front,List.map_cons,hb]
  change b.toNat.testBit 0 = b
  cases b <;> decide

theorem setPred_changes (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) (b : Bool)
    (hp : 0 < w) (hv : Fits v w) (hs : v i < 2) :
    Changes (setPred i b) input w v [] (Function.update v i b.toNat) := by
  cases w with
  | zero => omega
  | succ w =>
    let t := (List.range w).map (fun n => (v i).testBit n.succ)
    have he : digits (w+1) (v i) = (v i).testBit 0 :: t := by
      rw [digits,range_succ_front,List.map_cons,List.map_map]
      rfl
    have hl := digits_value _ _ (hv i)
    rw [he] at hl
    have h₀ : littleValue t = 0 := by
      change ((v i).testBit 0).toNat+2*littleValue t = v i at hl
      omega
    have hx : b::t = digits (w+1) b.toNat := by
      apply digits_of_value
      · simp [t]
      · change b.toNat+2*littleValue t = b.toNat
        omega
    have hE := put_eval (bank input (w+1) v) i b
    change Eval (put i b) (bank input (w+1) v) []
      ((bank input (w+1) v).setHead (.work i) ((Tape.start (digits (w+1) (v i))).put b)) at hE
    rw [he] at hE
    change Eval (put i b) (bank input (w+1) v) [] ((bank input (w+1) v).setHead (.work i) (Tape.start (b::t))) at hE
    rwa [hx,bank_set] at hE

theorem ifZero_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) (p q : Code r)
    {out : List Bool} {u : Values r} (h : Changes (if v i = 0 then p else q) input w v out u) :
    Changes (ifZero i p q) input w v out u := by
  have he := setWord_eq (bank_AtWord input w v i)
  have hf : Eval (if littleValue (digits w (v i)) = 0 then p else q)
      ((bank input w v).setHead (.work i) (Tape.start (digits w (v i)))) out (bank input w u) := by
    rw [he,digits_value _ _ (hv i)]
    exact h
  have hw := ifZero_eval (bank input w v) i (digits w (v i)) p q hf
  rwa [he] at hw

theorem below_pow (w : ℕ) (h : 0 < w) : 1 < 2^w := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  omega

theorem le_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (hw : 0 < w)
    {flag lhs rhs t u : Fin r} (hf : v flag < 2)
    (hlt : lhs ≠ t) (hrt : rhs ≠ t) (hru : rhs ≠ u) (htu : t ≠ u)
    (hft : flag ≠ t) (hfu : flag ≠ u) :
    ∃ z : Values r, Fits z w ∧ z flag = (decide (v lhs ≤ v rhs)).toNat ∧
      (∀ j, j ≠ flag → j ≠ t → j ≠ u → z j = v j) ∧
      Changes (Macro.le flag lhs rhs t u) input w v [] z := by
  let a := Function.update v t (v lhs)
  let b := Function.update a u (a rhs)
  let c := Function.update (Function.update b t (b t-b u)) u 0
  let z := Function.update c flag (decide (v lhs ≤ v rhs)).toNat
  have ha := updates_fit hv t (v lhs) (hv lhs)
  have hb := updates_fit ha u (a rhs) (ha rhs)
  have hc : Fits c w := updates_fit (updates_fit hb t _ ((Nat.sub_le ..).trans_lt (hb t))) u 0 (Nat.two_pow_pos w)
  have hf' : c flag < 2 := by simpa [c,b,a,hft,hfu] using hf
  have hs : c t = v lhs-v rhs := by simp [c,b,a,htu,hrt]
  have hd : (decide (v lhs ≤ v rhs)).toNat < 2^w := by
    cases h : decide (v lhs ≤ v rhs) <;> simp [h,Bool.toNat,Nat.two_pow_pos,below_pow _ hw]
  have hz : Fits z w := updates_fit hc flag _ hd
  have ht : ∀ j, j ≠ flag → j ≠ t → j ≠ u → z j = v j := by
    intro j h₁ h₂ h₃; simp [z,c,b,a,h₁,h₂,h₃]
  refine ⟨z,hz,by simp [z],ht,?_⟩
  apply Eval.seq (copy_changes input w v hlt)
  apply Eval.seq (copy_changes input w a hru)
  apply Eval.seq (subUsing_changes input w b hb htu)
  apply ifZero_changes input w c hc
  by_cases he : v lhs ≤ v rhs
  · have hh : c t = 0 := by rw [hs]; omega
    simpa [hh,z,he] using setPred_changes input w c flag true hw hc hf'
  · have hh : c t ≠ 0 := by rw [hs]; omega
    simpa [hh,z,he] using setPred_changes input w c flag false hw hc hf'

end Grid.Closed.Register
