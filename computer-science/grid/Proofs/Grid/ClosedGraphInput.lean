import Grid.ClosedGraphDecode
import Grid.ClosedOrder

/-! Tie the graph's encoded input-head position to its actual binary
input reader. Both end markers and the restoration of the input head
are part of the execution relation. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

private def inputCompare : Comparison 96 := ⟨![40,93,94],by decide⟩

private instance (i : Slot) : Decidable (inputCompare.Other i) := by
  unfold Comparison.Other
  infer_instance

private theorem keep_bits (t : Grid.Closed.Tape) (n : ℕ) : (t.walkRight n).bits = t.bits := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [Grid.Closed.Tape.walkRight,ih,Grid.Closed.Tape.right_bits]

private def interior : Program := Graph.cp 45 27 ≫ₛ Graph.dec 45 ≫ₛ seekInputBy 45 89 ≫ₛ
  .branch (.bit .input) (install 34 2) (install 34 1) ≫ₛ rewind .input

theorem interior_input (input : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w) (hcap : 3 < 2^w)
    {j : Fin input.length} (hj : v 27 = j.val+1) :
    ∃ z : Values 96, Fits z w ∧ z 34 = (if input.get j then 2 else 1) ∧
      (∀ k, k ≠ 34 → k ≠ 45 → k ≠ 89 → z k = v k) ∧
      Changes interior (Grid.Closed.Tape.start input) w v [] z := by
  let source := Grid.Closed.Tape.start input
  let a := Function.update v 45 (v 27)
  let b := Function.update a 45 (a 45-1)
  let c := Function.update b 89 0
  let t := source.walkRight j.val
  let code := if input.get j then 2 else 1
  let z := Function.update c 34 code
  have ha := updates_fit hv 45 _ (hv 27)
  have hb : Fits b w := updates_fit ha 45 _ ((Nat.sub_le ..).trans_lt (ha 45))
  have hc : Fits c w := updates_fit hb 89 0 (Nat.two_pow_pos w)
  have hFit : code < 2^w := by
    change (if input.get j then 2 else 1) < 2^w
    split <;> omega
  have hseek := seekInputBy_eval source w b hb (src := 45) (scratch := 89) (by decide)
  have hB : b 45 = j.val := by simp [a,b,hj]
  rw [hB,Grid.Closed.Tape.start_bits] at hseek
  have hlook : t.right.head? = some (input.get j) := by
    change (Grid.Closed.Tape.walkRight j.val (Grid.Closed.Tape.start input)).right.head? = _
    rw [Grid.Closed.Tape.walkRight_start,List.get?_eq_get j.isLt]
  have hbit : t.bit = input.get j := by
    cases hx : t.right with
    | nil => simp [hx] at hlook
    | cons h xs =>
      rw [hx] at hlook
      simpa only [Grid.Closed.Tape.bit,hx,List.headD_cons] using Option.some.inj hlook
  have hstore : (Test.bit (.input : Head 96)).eval (bank t w c) = input.get j := hbit
  have hi := install_changes t w c 34 code hFit
  have he : Eval (.branch (.bit .input) (install 34 2) (install 34 1)) (bank t w c) [] (bank t w z) := by
    cases hx : input.get j with
    | false => exact .no (hstore.trans hx) (by simpa [code,hx,z] using hi)
    | true => exact .yes (hstore.trans hx) (by simpa [code,hx,z] using hi)
  have hr := rewind_eval (bank t w z) (.input : Head 96)
  change Eval (rewind (.input : Head 96)) (bank t w z) [] (bank (Grid.Closed.Tape.start t.bits) w z) at hr
  have hSource : t.bits = input := by
    change (Grid.Closed.Tape.walkRight j.val (Grid.Closed.Tape.start input)).bits = input
    rw [keep_bits,Grid.Closed.Tape.start_bits]
  rw [hSource] at hr
  refine ⟨z,updates_fit hc 34 _ hFit,by simp [z,code],?_,?_⟩
  · intro j h₁ h₂ h₃; simp [z,c,b,a,h₁,h₂,h₃]
  · exact (cp_changes source w v 45 27).seq ((dec_changes source w a ha 45).seq (hseek.seq (he.seq hr)))

theorem input_changes (input : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w) (hcap : 3 < 2^w)
    (i : Fin (input.length+2)) (hi : v 27 = i.val) (hend : v 2 = input.length+1) (hf : v 40 < 2) :
    ∃ z : Values 96, Fits z w ∧ z 34 = symbolNumber (inputSymbol input.get i) ∧ z 40 < 2 ∧
      (∀ j, j ≠ 34 → j ≠ 40 → j ≠ 45 → j ≠ 89 → j ≠ 93 → j ≠ 94 → z j = v j) ∧
      Changes (readInput 34 27) (Grid.Closed.Tape.start input) w v [] z := by
  let source := Grid.Closed.Tape.start input
  have hw : 0 < w := by cases w <;> simp_all
  by_cases h0 : i.val = 0
  · let z := Function.update v 34 0
    refine ⟨z,updates_fit hv 34 0 (Nat.two_pow_pos w),by simp [z,inputSymbol,h0,symbolNumber],by simpa [z],?_,?_⟩
    · intro j h₁ _ _ _ _ _; simp [z,h₁]
    · apply ifZero_changes source w v hv
      rw [hi,h0,if_pos rfl]
      exact install_changes source w v 34 0 (Nat.two_pow_pos w)
  · obtain ⟨u,⟨hu,hUF,hK⟩,hE⟩ := inputCompare.checkEQ_changes source w v hv hw hf
      (a := 27) (b := 2) (by decide) (by decide)
    have hb : u 27 = i.val := (hK 27 (by decide)).trans hi
    have hUF' : u 40 = (decide (i.val = input.length+1)).toNat := by simpa [inputCompare,hi,hend] using hUF
    have he := hE
    change Changes (testEq 40 27 2) source w v [] u at he
    by_cases h1 : i.val = input.length+1
    · let z := Function.update u 34 3
      refine ⟨z,updates_fit hu 34 3 hcap,by simp [z,inputSymbol,h0,h1,symbolNumber],?_,?_,?_⟩
      · simp [z,hUF',h1]
      · intro j h₁ h₂ _ _ h₅ h₆
        simp [z,h₁]
        exact hK j (by intro k; fin_cases k <;> first | exact h₂ | exact h₅ | exact h₆)
      · apply ifZero_changes source w v hv
        rw [hi,if_neg h0]
        apply Eval.seq he
        exact branch_flag source w u hw 40 true (by simpa [h1] using hUF') _ _ (install_changes source w u 34 3 hcap)
    · let j : Fin input.length := ⟨i.val-1,by have := i.isLt; omega⟩
      obtain ⟨z,hz,hzR,hzK,hzE⟩ := @Grid.Closed.Graph.interior_input input w u hu hcap j (by dsimp [j]; omega)
      refine ⟨z,hz,?_,?_,?_,?_⟩
      · simp only [inputSymbol,dif_neg h0,dif_neg h1]
        change z 34 = symbolNumber (if input.get j then .one else .zero)
        rw [hzR]
        cases input.get j <;> rfl
      · rw [hzK 40 (by decide) (by decide) (by decide),hUF']
        exact flag_lt_two _
      · intro k h₁ h₂ h₃ h₄ h₅ h₆
        rw [hzK k h₁ h₃ h₄]
        exact hK k (by intro j; fin_cases j <;> first | exact h₂ | exact h₅ | exact h₆)
      · apply ifZero_changes source w v hv
        rw [hi,if_neg h0]
        apply Eval.seq he
        exact branch_flag source w u hw 40 false (by simpa [h1] using hUF') _ _ hzE

end Grid.Closed.Graph
