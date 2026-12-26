import Grid.FiniteAdderPack

/-! The three numerical compiler primitives. They operate on a pair
of canonical little-endian number trees on stack zero and return one
canonical tree on stack one. -/
namespace Grid.FiniteAdder
open FiniteLower ApproxRun FiniteProgram Pipeline.Binary

def registers (swap : Bool) : Registers stacks :=
  if swap then ⟨right,left,work,by decide,by decide,by decide⟩
  else ⟨left,right,work,by decide,by decide,by decide⟩

def flagExit : Bool → Unit ⊕ Unit
  | true => .inl ()
  | false => .inr ()

def result (kind : RippleKind) (swap : Bool) (a b : List Bool) : RippleOutput :=
  if swap then ripple kind false b a else ripple kind false a b

def prepare (kind : RippleKind) (swap : Bool) : Block stacks (Unit ⊕ Unit) :=
  unpack.sequence ((Ripple.block (registers swap) kind false).result flagExit)

theorem prepare_run (kind : RippleKind) (swap : Bool) (h : Head) (o : List Bool) (a b : List Bool) :
    let R := result kind swap a b
    ∃ n ≤ 7*(a.length+b.length)+10,
      (prepare kind swap).Run n (frame h o (rawPair a b) [] [] [] []) (flagExit R.flag)
        (frame h o [] [] [] ((symbols R.digits).reverse) []) := by
  let s := frame h o [] [] [] [] []
  have H : ∃ n ≤ 3*(a.length+b.length)+2,
      (Ripple.block (registers swap) kind false).Run n (frame h o [] [] (symbols a) [] (symbols b))
        (result kind swap a b).flag (frame h o [] [] [] ((symbols (result kind swap a b).digits).reverse) []) := by
    cases swap
    · simpa only [registers,if_false,Bool.false_eq_true,Registers.load,s,write_left,write_right,write_work,
        List.append_nil,symbols,List.map_nil,result] using Ripple.run (registers false) kind false s a b []
    · simpa only [registers,if_true,Registers.load,s,write_left,write_right,write_work,
        List.append_nil,symbols,List.map_nil,result,Nat.add_comm b.length a.length] using
          Ripple.run (registers true) kind false s b a []
  obtain ⟨n,hn,hN⟩ := H
  have H' := Block.result_run (Ripple.block (registers swap) kind false) flagExit hN
  refine ⟨4*(a.length+b.length)+8+n,by omega,?_⟩
  exact Block.sequence_run _ _ (unpack_run h o a b) H'

def carryNumber : Block stacks Unit := (Block.push work .one).sequence number

theorem carryNumber_run (h : Head) (o : List Bool) (w : List Bool) :
    ∃ n ≤ 3*w.length+9, carryNumber.Run n (frame h o [] [] [] (symbols w) []) ()
      (frame h o [] (encode .num (value (true::w).reverse)) [] [] []) := by
  have h₀ : (Block.push work .one).Run 1 (frame h o [] [] [] (symbols w) []) ()
      (frame h o [] [] [] (symbols (true::w)) []) := by
    have H := Block.push_run work .one (frame h o [] [] [] (symbols w) [])
    change (Block.push work .one).Run 1 (frame h o [] [] [] (symbols w) []) ()
      ((frame h o [] [] [] (symbols w) []).write work (symbols (true::w))) at H
    simpa only [write_work] using H
  obtain ⟨n,hn,h₁⟩ := number_run h o (true::w)
  exact ⟨1+n,by simp only [List.length_cons] at hn; omega,Block.sequence_run _ _ h₀ h₁⟩

def add : Block stacks Unit := (prepare .plus false).branch carryNumber number

def sub : Block stacks Unit := (prepare .minus false).branch (clearAndPut (encode .num 0)) number

def le : Block stacks Unit :=
  (prepare .minus true).branch (clearAndPut (encode .bit false)) (clearAndPut (encode .bit true))

def answer {α : Type} (d : Data α) (h : Head) (out : List Bool) (x : α) : Ports stacks :=
  ⟨h,Function.update (fun _ => []) 1 (encode d x),out⟩

theorem answer_frame {α : Type} (d : Data α) (h : Head) (out : List Bool) (x : α) :
    answer d h out x = frame h out [] (encode d x) [] [] [] := by
  unfold answer
  congr 1
  funext j
  fin_cases j <;> rfl

theorem checkedDigits_length (m : ℕ) : (BudgetVerify.checkedDigits m).length = m.size := by
  rw [BudgetVerify.checkedDigits,List.length_map,List.length_finRange,BudgetVerify.binaryWidth_eq]

theorem pair_width_digits (x : ℕ × ℕ) :
    (BudgetVerify.checkedDigits x.1).length+(BudgetVerify.checkedDigits x.2).length =
      FiniteProgram.width x := by
  simp only [checkedDigits_length,FiniteProgram.width,CircuitRun.binarySize_spec]

theorem add_run (x : ℕ × ℕ) (h : Head) (o : List Bool) :
    ∃ n ≤ 32*(FiniteProgram.width x+1), add.Run n (begin h o x.1 x.2) ()
      (answer .num h o (x.1+x.2)) := by
  let a := BudgetVerify.checkedDigits x.1
  let b := BudgetVerify.checkedDigits x.2
  let R := ripple .plus false a b
  let w := R.digits.reverse
  have hW : a.length+b.length = FiniteProgram.width x := pair_width_digits x
  have hl : w.length ≤ a.length+b.length := by simpa only [w,R,List.length_reverse] using ripple_length .plus false a b
  obtain ⟨n,hn,h₀⟩ := prepare_run .plus false h o a b
  change (prepare .plus false).Run n (frame h o (rawPair a b) [] [] [] []) (flagExit R.flag)
    (frame h o [] [] [] (symbols R.digits).reverse []) at h₀
  rw [← symbols_reverse] at h₀
  have hVal := plus_completed a b
  change value (R.digits++if R.flag then [true] else []) = value a+value b at hVal
  rw [begin_frame,answer_frame]
  cases hc : R.flag with
  | true =>
    have hO : value (true::w).reverse = x.1+x.2 := by
      simpa only [hc,if_true,w,List.reverse_cons,List.reverse_reverse,a,b,checkedDigits_value] using hVal
    obtain ⟨j,hj,H⟩ := carryNumber_run h o w
    rw [hO] at H
    exact ⟨n+j,by rw [← hW]; omega,Block.branch_left _ _ _ (hc ▸ h₀) H⟩
  | false =>
    have hO : value w.reverse = x.1+x.2 := by
      simpa only [hc,Bool.false_eq_true,if_false,List.append_nil,w,List.reverse_reverse,a,b,checkedDigits_value]
        using hVal
    obtain ⟨j,hj,H⟩ := number_run h o w
    rw [hO] at H
    exact ⟨n+j,by rw [← hW]; omega,Block.branch_right _ _ _ (hc ▸ h₀) H⟩

theorem sub_run (x : ℕ × ℕ) (h : Head) (o : List Bool) :
    ∃ n ≤ 32*(FiniteProgram.width x+1), sub.Run n (begin h o x.1 x.2) ()
      (answer .num h o (x.1-x.2)) := by
  let a := BudgetVerify.checkedDigits x.1
  let b := BudgetVerify.checkedDigits x.2
  let R := ripple .minus false a b
  let w := R.digits.reverse
  have hW : a.length+b.length = FiniteProgram.width x := pair_width_digits x
  have hl : w.length ≤ a.length+b.length := by simpa only [w,R,List.length_reverse] using ripple_length .minus false a b
  obtain ⟨n,hn,h₀⟩ := prepare_run .minus false h o a b
  change (prepare .minus false).Run n (frame h o (rawPair a b) [] [] [] []) (flagExit R.flag)
    (frame h o [] [] [] (symbols R.digits).reverse []) at h₀
  rw [← symbols_reverse] at h₀
  have hVal := minus_truncated a b
  change value (if R.flag then [] else R.digits) = value a-value b at hVal
  rw [begin_frame,answer_frame]
  cases hc : R.flag with
  | true =>
    have hO : 0 = x.1-x.2 := by simpa only [hc,if_true,value_nil,a,b,checkedDigits_value] using hVal
    have H := clearAndPut_run h o (symbols w) (encode .num 0)
    rw [← hO]
    refine ⟨_,?_ ,Block.branch_left _ _ _ (hc ▸ h₀) H⟩
    rw [← hW]
    have hlen : (encode .num 0).length = 2 := rfl
    simp only [symbols,List.length_map,hlen]
    omega
  | false =>
    have hO : value w.reverse = x.1-x.2 := by
      simpa only [hc,Bool.false_eq_true,if_false,w,List.reverse_reverse,a,b,checkedDigits_value] using hVal
    obtain ⟨j,hj,H⟩ := number_run h o w
    rw [hO] at H
    exact ⟨n+j,by rw [← hW]; omega,Block.branch_right _ _ _ (hc ▸ h₀) H⟩

theorem le_run (x : ℕ × ℕ) (h : Head) (o : List Bool) :
    ∃ n ≤ 32*(FiniteProgram.width x+1), le.Run n (begin h o x.1 x.2) ()
      (answer .bit h o (decide (x.1 ≤ x.2))) := by
  let a := BudgetVerify.checkedDigits x.1
  let b := BudgetVerify.checkedDigits x.2
  let R := ripple .minus false b a
  let w := R.digits.reverse
  have hW : a.length+b.length = FiniteProgram.width x := pair_width_digits x
  have hl : w.length ≤ a.length+b.length := by
    simpa only [w,R,List.length_reverse,Nat.add_comm b.length a.length] using ripple_length .minus false b a
  obtain ⟨n,hn,h₀⟩ := prepare_run .minus true h o a b
  change (prepare .minus true).Run n (frame h o (rawPair a b) [] [] [] []) (flagExit R.flag)
    (frame h o [] [] [] (symbols R.digits).reverse []) at h₀
  rw [← symbols_reverse] at h₀
  have hB : R.flag = true ↔ x.2 < x.1 := by simpa only [a,b,checkedDigits_value] using borrow_flag b a
  rw [begin_frame,answer_frame]
  cases hc : R.flag with
  | true =>
    have hO : decide (x.1 ≤ x.2) = false := decide_eq_false (not_le_of_gt (hB.mp hc))
    rw [hO]
    have H := clearAndPut_run h o (symbols w) (encode .bit false)
    refine ⟨_,?_ ,Block.branch_left _ _ _ (hc ▸ h₀) H⟩
    rw [← hW]
    have hlen : (encode .bit false).length = 3 := rfl
    simp only [symbols,List.length_map,hlen]
    omega
  | false =>
    have hO : decide (x.1 ≤ x.2) = true := decide_eq_true (Nat.le_of_not_gt (fun e => by
      have hh := hB.mpr e
      rw [hc] at hh
      contradiction))
    rw [hO]
    have H := clearAndPut_run h o (symbols w) (encode .bit true)
    refine ⟨_,?_ ,Block.branch_right _ _ _ (hc ▸ h₀) H⟩
    rw [← hW]
    have hlen : (encode .bit true).length = 3 := rfl
    simp only [symbols,List.length_map,hlen]
    omega

end Grid.FiniteAdder
