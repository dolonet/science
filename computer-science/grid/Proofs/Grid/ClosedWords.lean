import Grid.ClosedDigits

/-! Clear a register and install a fixed binary literal without resizing
it. These lemmas provide the initial word representations for the
arithmetic routines. -/
namespace Grid.Closed.Macro
open Code CircuitRun CircuitTape

theorem eraseTail_eval (s : Store r) (i : Fin r) (a b : List Bool) :
    let body := put i false ≫ₛ move (.work i) .right
    Eval (.repeatWhile (.not (.endmark (.work i))) body) (s.setHead (.work i) ⟨a,b⟩) []
      (s.setHead (.work i) ⟨List.replicate b.length false++a,[]⟩) := by
  induction b generalizing a with
  | nil => exact Eval.stop (by simp [Test.eval,Tape.endmark])
  | cons x b ih =>
    have hp := put_eval (s.setHead (.work i) ⟨a,x::b⟩) i false
    simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
    have hm := move_eval (s.setHead (.work i) ⟨a,false::b⟩) (.work i) .right
    simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hm
    have he := Eval.again (b := .not (.endmark (.work i))) (by simp [Test.eval,Tape.endmark]) (hp.seq hm) (ih (false::a))
    simpa only [List.length_cons,replicate_snoc,List.append_assoc,List.singleton_append] using he

theorem erase_eval (s : Store r) (i : Fin r) (l : List Bool) :
    Eval (erase i) (s.setHead (.work i) (Tape.start l)) []
      (s.setHead (.work i) (Tape.start (List.replicate l.length false))) := by
  have hp := eraseTail_eval s i [] l
  simp only [List.append_nil] at hp
  have hr := rewind_eval (s.setHead (.work i) ⟨List.replicate l.length false,[]⟩) (.work i)
  simp only [Store.get_setHead,Tape.bits,List.reverse_replicate,List.append_nil,Store.setHead_setHead] at hr
  exact hp.seq hr

theorem installBits_eval (s : Store r) (i : Fin r) (written a b : List Bool) (h : written.length ≤ b.length) :
    Eval (installBits i written) (s.setHead (.work i) ⟨a,b⟩) []
      (s.setHead (.work i) ⟨written.reverse++a,b.drop written.length⟩) := by
  induction written generalizing a b with
  | nil => exact .skip _
  | cons x t ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have hp := put_eval (s.setHead (.work i) ⟨a,y::b⟩) i x
      simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
      have hm := move_eval (s.setHead (.work i) ⟨a,x::b⟩) (.work i) .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hm
      simpa only [installBits,List.reverse_cons,List.length_cons,List.drop_succ_cons,List.append_assoc,List.singleton_append] using
        hp.seq (hm.seq (ih (x::a) b (by simpa using h)))

private theorem drop_repl (length k : ℕ) (b : Bool) :
    (List.replicate length b).drop k = List.replicate (length-k) b := by
  induction length generalizing k with
  | zero => simp
  | succ length ih => cases k <;> simp [List.replicate_succ,ih]

theorem install_eval (s : Store r) (i : Fin r) (n : ℕ) (l : List Bool) (h : (literalBits n).length ≤ l.length) :
    Eval (install i n) (s.setHead (.work i) (Tape.start l)) []
      (s.setHead (.work i) (Tape.start (literalBits n ++ List.replicate (l.length-(literalBits n).length) false))) := by
  have he := erase_eval s i l
  have hb := installBits_eval s i (literalBits n) [] (List.replicate l.length false) (by simpa using h)
  simp only [List.append_nil,drop_repl] at hb
  have hr := rewind_eval (s.setHead (.work i)
    ⟨(literalBits n).reverse,List.replicate (l.length-(literalBits n).length) false⟩) (.work i)
  simp only [Store.get_setHead,Tape.bits,List.reverse_reverse,Store.setHead_setHead] at hr
  exact he.seq (hb.seq hr)

theorem little_pad (l : List Bool) (width : ℕ) :
    littleValue (l++List.replicate width false) = littleValue l := by
  induction l with
  | nil => exact little_zeros width
  | cons b l ih => exact congrArg (fun a => b.toNat+2*a) ih

private theorem lowBit_value (n : ℕ) : (n.testBit 0).toNat = n%2 := by
  rw [Nat.testBit_zero]
  have he := Nat.mod_lt n (by decide : 0 < 2)
  by_cases hn : n % 2 = 1 <;> simp [hn]; omega

theorem range_succ_front (n : ℕ) : List.range (n+1) = 0::(List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ,ih]
    rw [List.range_succ,List.map_append]
    rfl

theorem lowBits_value (n k : ℕ) : littleValue ((List.range k).map n.testBit) = n % 2^k := by
  induction k generalizing n with
  | zero => simp [littleValue,Nat.mod_one]
  | succ k ih =>
    rw [range_succ_front,List.map_cons,List.map_map]
    change (n.testBit 0).toNat+2*littleValue ((List.range k).map (fun i => n.testBit (i+1))) = _
    simp only [← Nat.succ_eq_add_one,Nat.testBit_succ,lowBit_value,ih]
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2]
    have hk : n/2%2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : n%2 + 2*(n/2%2^k) < 2*2^k := by omega
    have nx : n = n%2 + (2*(n/2%2^k) + (2*2^k)*(n/2/2^k)) := by
      have he := congrArg (2*·) (Nat.mod_add_div (n/2) (2^k))
      simp only [Nat.mul_add,← Nat.mul_assoc] at he
      omega
    have hx : n = (n%2 + 2*(n/2%2^k)) + (2*2^k)*(n/2/2^k) := by rw [← Nat.add_assoc] at nx; exact nx
    conv_rhs => rw [hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

@[simp] theorem literalBits_len (n : ℕ) : (literalBits n).length = n.size := by
  simp [literalBits]

@[simp] theorem literalBits_value (n : ℕ) : littleValue (literalBits n) = n := by
  rw [literalBits,lowBits_value,binarySize_spec,Nat.mod_eq_of_lt (Nat.lt_size_self n)]

theorem install_value (s : Store r) (i : Fin r) (n : ℕ) (l : List Bool) (h : n < 2^l.length) :
    ∃ b : List Bool, b.length = l.length ∧ littleValue b = n ∧
      Eval (install i n) (s.setHead (.work i) (Tape.start l)) [] (s.setHead (.work i) (Tape.start b)) := by
  have hb := Nat.size_le.mpr h
  have h' : (literalBits n).length ≤ l.length := (literalBits_len n).symm ▸ hb
  refine ⟨_,?_,?_,install_eval s i n l h'⟩
  · simp only [List.length_append,List.length_replicate]; omega
  · rw [little_pad,literalBits_value]

end Grid.Closed.Macro
