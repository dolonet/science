import Grid.ClosedRuler
import Grid.ClosedCapacity

/-! Initialise the length, right-end index, and logarithmic width
registers using the worker's short bootstrap tape. -/
namespace Grid.Closed.Graph
open Register Code Macro CircuitTape CircuitRun LogGraph

def initialWidth (M : LogGraph.Machine q a) (n : ℕ) := scale M*(n+2).size

def setupLength : Program :=
  copyShort 0 1 ≫ₛ cp 2 1 ≫ₛ dec 2 ≫ₛ ruler 0 49 ≫ₛ countRuler 49 3

def shortWord (bits : List Bool) := countInput bits [false,true]

def BootValues (bits : List Bool) : Values 96 :=
  fun i => if i = 1 then bits.length+2 else if i = 2 then bits.length+1 else
    if i = 3 then (bits.length+2).size else if i = 49 then 2^(bits.length+2).size-1 else 0

def paddedBank (bits : List Bool) (w : ℕ) (v : Values 96) : Store 96 :=
  (bank (.start bits) w v).replace 0 (.start (shortWord bits))

theorem padded_zero (M : LogGraph.Machine q a) (bits : List Bool) :
    initialStore 0 (scale M) bits = paddedBank bits (initialWidth M bits.length) (fun _ => 0) := by
  have B := (bootstrap_digits bits).2
  have hL : (shortWord bits).length*scale M = initialWidth M bits.length := by
    change (shortWord bits).length*scale M = scale M*(bits.length+2).size
    rw [show (shortWord bits).length = (bits.length+2).size from B,Nat.mul_comm]
  have hZ : List.replicate (initialWidth M bits.length) false = digits (initialWidth M bits.length) 0 :=
    digits_of_value (by rw [List.length_replicate]) (little_zeros _)
  unfold initialStore frameStore paddedBank
  dsimp only
  change _ = (bank _ _ _).setHead (.work 0) _
  apply congrArg (Store.mk (.start bits))
  funext i
  have hmem : i ∈ (List.finRange 96).filter (· ≠ (0 : Slot)) ↔ i ≠ 0 := by rw [List.mem_filter]; simp [List.mem_finRange]
  change (if i ∈ (List.finRange 96).filter (· ≠ (0 : Slot)) then
    Tape.start (List.replicate ((shortWord bits).length*scale M) false) else
    ((Store.start 96 bits).setHead (.work 0) (.start (shortWord bits))).work i) =
    ((bank (.start bits) (initialWidth M bits.length) (fun _ => 0)).setHead (.work 0) (.start (shortWord bits))).work i
  by_cases h : i = 0
  · rw [if_neg (fun m => hmem.mp m h)]
    subst i
    simp
  · rw [if_pos (hmem.mpr h),hL,hZ,Store.setHead,Store.work_replace_other _ _ _ _ h]
    rfl

private theorem padded_set (bits : List Bool) (w : ℕ) (v : Values 96) (j : Slot) (h : j ≠ 0) (n : ℕ) :
    (paddedBank bits w v).setHead (.work j) (.start (digits w n)) =
      paddedBank bits w (Function.update v j n) := by
  change ((bank _ _ _).setHead (.work 0) _).setHead (.work j) _ = (bank _ _ _).setHead (.work 0) _
  rw [Store.setHead_comm _ (.work 0) (.work j) _ _ (fun e => h (Head.work.inj e).symm),bank_set]

theorem width_size (n : ℕ) : logWidth n = (n+2).size := by
  rw [← BudgetVerify.binaryWidth_eq, BudgetVerify.binaryWidth, if_neg (by omega)]
  rfl

theorem setupLength_eval (M : LogGraph.Machine q a) (bits : List Bool) :
    Eval setupLength (initialStore 0 (scale M) bits) []
      (paddedBank bits (initialWidth M bits.length) (BootValues bits)) := by
  let k := (bits.length+2).size
  let w := initialWidth M bits.length
  let x := shortWord bits
  let src := Grid.Closed.Tape.start bits
  have h0 := bootstrap_digits bits
  have hXv : littleValue x = bits.length+2 := h0.1
  have hXl : x.length = k := h0.2
  have hkw : k ≤ w := Nat.le_mul_of_pos_left k (Nat.lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_left 24 _))
  have hNF : bits.length+2 < 2^w := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hkw)
  have hKF : k < 2^w := ((width_size bits.length).symm.trans_le (logWidth_le_input bits.length)).trans_lt hNF
  let v : Values 96 := fun _ => 0
  let a := Function.update v 1 (bits.length+2)
  let b := Function.update a 2 (bits.length+2)
  let c := Function.update b 2 (bits.length+1)
  let d := Function.update c 49 (2^k-1)
  let e := Function.update d 3 k
  have hv : Fits v w := fun _ => Nat.two_pow_pos w
  have ha := updates_fit hv 1 (bits.length+2) hNF
  have hb := updates_fit ha 2 (bits.length+2) hNF
  have hdigit : x ++ List.replicate (w-x.length) false = digits w (bits.length+2) := by
    apply digits_of_value
    · rw [List.length_append,List.length_replicate,hXl]
      exact Nat.add_sub_of_le hkw
    · rw [little_pad]
      exact hXv
  have haE := copyShort_eval (bank src w v) (i := 0) (j := 1) (by decide) x (digits w (v 1))
    (by simpa [hXl] using hkw)
  simp only [digits_length,hdigit] at haE
  have haE' : Eval (copyShort 0 1) (paddedBank bits w v) [] (paddedBank bits w a) := by
    rw [show (bank src w v).setHead (.work 0) (.start x) = paddedBank bits w v from rfl,
      padded_set bits w v 1 (by decide),padded_set bits w v 1 (by decide),
      Function.update_eq_self] at haE
    exact haE
  have hbE : Eval (cp 2 1) (paddedBank bits w a) [] (paddedBank bits w b) := by
    have H := Code.Eval.keep (cp_changes src w a 2 1) 0 (.start x) (by decide)
    simpa [a,b] using H
  have hcE : Eval (dec 2) (paddedBank bits w b) [] (paddedBank bits w c) := by
    have H := Code.Eval.keep (dec_changes src w b hb 2) 0 (.start x) (by decide)
    simpa [b,c] using H
  have hMask : List.replicate x.length true ++ List.replicate (w-x.length) false = digits w (2^k-1) := by
    apply digits_of_value
    · rw [List.length_append,List.length_replicate,List.length_replicate,hXl]
      exact Nat.add_sub_of_le hkw
    · rw [little_pad,hXl]
      have H := all_true_value k
      omega
  have hr := ruler_eval (bank src w c) (i := 0) (j := 49) (by decide) x (digits w (c 49))
    (by simpa [hXl] using hkw)
  simp only [digits_length,hMask] at hr
  have hdE : Eval (ruler 0 49) (paddedBank bits w c) [] (paddedBank bits w d) := by
    rw [show (bank src w c).setHead (.work 0) (.start x) = paddedBank bits w c from rfl,
      padded_set bits w c 49 (by decide),padded_set bits w c 49 (by decide),
      Function.update_eq_self] at hr
    exact hr
  have hc : Fits c w := updates_fit hb 2 _ (by omega)
  have hRest : (List.replicate (w-k) false).headD false = false := by cases w-k <;> rfl
  have hMask' : List.replicate k true ++ List.replicate (w-k) false = digits w (2^k-1) := by rwa [hXl] at hMask
  have hCount := countRuler_eval src w c hc (i := 49) (j := 3) (by decide) k hKF _ hRest
  rw [hMask'] at hCount
  change Eval _ ((bank src w c).setHead (.work 49) _) [] ((bank src w _).setHead (.work 49) _) at hCount
  simp only [bank_set] at hCount
  have hSwap : Function.update (Function.update c 3 k) 49 (2^k-1) = e := by
    exact Function.update_comm (by decide : (3 : Slot) ≠ 49) _ _ _
  rw [hSwap] at hCount
  have hEnd : e = BootValues bits := by
    funext j
    by_cases h1 : j = 1
    · subst j; simp [e,d,c,b,a,BootValues]
    by_cases h2 : j = 2
    · subst j; simp [e,d,c,b,a,BootValues]
    by_cases h3 : j = 3
    · subst j; simp [e,d,c,b,a,BootValues,k]
    by_cases h49 : j = 49
    · subst j; simp [e,d,c,b,a,BootValues,k]
    simp [e,d,c,b,a,BootValues,v,h1,h2,h3,h49]
  have heE : Eval (countRuler 49 3) (paddedBank bits w d) [] (paddedBank bits w e) :=
    Code.Eval.keep hCount 0 (.start x) (by decide)
  rw [padded_zero,← hEnd]
  exact haE'.seq (hbE.seq (hcE.seq (hdE.seq heE)))

end Grid.Closed.Graph
