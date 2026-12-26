import Grid.ClosedWords

/-! Read back fixed-width physical banks as natural-valued registers.
A word of a fixed width is determined by its little-endian value. -/
namespace Grid.Closed.Register
open Code Macro CircuitRun CircuitTape

abbrev Values (r : ℕ) := Fin r → ℕ

def Fits (v : Values r) (w : ℕ) : Prop := ∀ i, v i < 2^w

def digits (w n : ℕ) : List Bool := (List.range w).map n.testBit

def bank (input : Tape) (w : ℕ) (v : Values r) : Store r := ⟨input,fun i => Tape.start (digits w (v i))⟩

@[simp] theorem digits_length (w n : ℕ) : (digits w n).length = w := by simp [digits]

@[simp] theorem digits_value (w n : ℕ) (h : n < 2^w) : littleValue (digits w n) = n :=
  (lowBits_value n w).trans (Nat.mod_eq_of_lt h)

theorem little_injective {a b : List Bool} (hl : a.length = b.length)
    (hv : littleValue a = littleValue b) : a = b := by
  induction a generalizing b with
  | nil => exact List.length_eq_zero.mp hl.symm |>.symm
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      have hp : x.toNat + 2*littleValue a = y.toNat + 2*littleValue b := hv
      have hh : x = y := by cases x <;> cases y <;> simp [Bool.toNat] at hp ⊢ <;> omega
      subst y
      exact congrArg (List.cons x) (ih (by simpa using hl) (by omega))

theorem digits_of_value {a : List Bool} {w n : ℕ} (hl : a.length = w) (hv : littleValue a = n) :
    a = digits w n := by
  have hn := littleValue_lt a
  rw [hl,hv] at hn
  exact little_injective (hl.trans (digits_length ..).symm) (hv.trans (digits_value _ _ hn).symm)

abbrev Changes (p : Code r) (input : Tape) (w : ℕ) (v : Values r) (out : List Bool) (u : Values r) :=
  Eval p (bank input w v) out (bank input w u)

@[simp] theorem bank_set (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) (n : ℕ) :
    (bank input w v).setHead (.work i) (Tape.start (digits w n)) = bank input w (Function.update v i n) := by
  have hw (j : Fin r) : ((bank input w v).setHead (.work i) (Tape.start (digits w n))).work j =
      (bank input w (Function.update v i n)).work j := by
    by_cases h : j = i
    · subst j; simp [bank]
    · simp [bank,Store.setHead,Store.work_replace_other _ _ _ _ h,h]
  exact congrArg (Store.mk input) (funext hw)

theorem bank_AtWord (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) :
    AtWord (bank input w v) i (digits w (v i)) := rfl

theorem updates_fit {v : Values r} {w : ℕ} (h : Fits v w) (i : Fin r) (n : ℕ) (hn : n < 2^w) :
    Fits (Function.update v i n) w := by
  intro j
  by_cases he : j = i
  · subst j; simpa using hn
  · simpa [he] using h j

theorem copy_changes (input : Tape) (w : ℕ) (v : Values r) {i j : Fin r} (h : i ≠ j) :
    Changes (copyLimited i j) input w v [] (Function.update v j (v i)) := by
  let s := bank input w v
  have ha := bank_AtWord input w v i
  have hb := bank_AtWord input w v j
  have he := copy_eval s (.work i) j (fun e => h (Head.work.inj e)) (digits w (v i)) (digits w (v j)) (by simp)
  rw [setWord_eq ha,setWord_eq hb] at he
  rwa [bank_set] at he

theorem install_changes (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) (n : ℕ) (h : n < 2^w) :
    Changes (install i n) input w v [] (Function.update v i n) := by
  obtain ⟨l,hl,hv,he⟩ := install_value (bank input w v) i n (digits w (v i)) (by simpa using h)
  rw [digits_length] at hl
  rw [setWord_eq (bank_AtWord input w v i),digits_of_value hl hv,bank_set] at he
  exact he

theorem erase_changes (input : Tape) (w : ℕ) (v : Values r) (i : Fin r) :
    Changes (erase i) input w v [] (Function.update v i 0) := by
  have he := erase_eval (bank input w v) i (digits w (v i))
  have hz : List.replicate w false = digits w 0 := digits_of_value (by simp) (little_zeros w)
  rwa [setWord_eq (bank_AtWord input w v i),digits_length,hz,bank_set] at he

theorem dec_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) :
    Changes (decrement i) input w v [] (Function.update v i (v i-1)) := by
  have he := decrement_eval (bank input w v) i (digits w (v i))
  have hl := decValue_length (digits w (v i))
  rw [digits_length] at hl
  have hs : littleValue (decValue (digits w (v i))) = v i-1 := by rw [decValue_value,digits_value _ _ (hv i)]
  rwa [setWord_eq (bank_AtWord input w v i),digits_of_value hl hs,bank_set] at he

theorem inc_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) (h : v i+1 < 2^w) :
    Changes (bumpFixed i) input w v [] (Function.update v i (v i+1)) := by
  have he := bumpFixed_eval (bank input w v) i (digits w (v i)) (by simpa [digits_value _ _ (hv i)] using h)
  have hm := he.size (bumpFixed_noExtend i) i
  simp only [Store.work_setHead_work,Tape.start_size,digits_length] at hm
  have hs : littleValue (increment (digits w (v i))) = v i+1 := by rw [increment_value,digits_value _ _ (hv i)]
  rwa [setWord_eq (bank_AtWord input w v i),digits_of_value hm hs,bank_set] at he

theorem addUsing_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) {i j : Fin r} (h : i ≠ j)
    (hfit : v i+v j < 2^w) :
    Changes (addUsing i j) input w v [] (Function.update (Function.update v i (v i+v j)) j 0) := by
  obtain ⟨c,d,hc,hd,h₁,h₂,he⟩ := addUsing_value (bank input w v) h (digits w (v i)) (digits w (v j))
    (by simpa [digits_value _ _ (hv i),digits_value _ _ (hv j)] using hfit)
  rw [digits_length] at hc hd
  rw [digits_value _ _ (hv i),digits_value _ _ (hv j)] at h₁
  rwa [setWord_eq (bank_AtWord input w v i),setWord_eq (bank_AtWord input w v j),
    digits_of_value hc h₁,digits_of_value hd h₂,bank_set,bank_set] at he

theorem subUsing_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) {i j : Fin r} (h : i ≠ j) :
    Changes (subUsing i j) input w v [] (Function.update (Function.update v i (v i-v j)) j 0) := by
  obtain ⟨c,d,hc,hd,h₁,h₂,he⟩ := subUsing_value (bank input w v) h (digits w (v i)) (digits w (v j))
  rw [digits_length] at hc hd
  rw [digits_value _ _ (hv i),digits_value _ _ (hv j)] at h₁
  rwa [setWord_eq (bank_AtWord input w v i),setWord_eq (bank_AtWord input w v j),
    digits_of_value hc h₁,digits_of_value hd h₂,bank_set,bank_set] at he

end Grid.Closed.Register
