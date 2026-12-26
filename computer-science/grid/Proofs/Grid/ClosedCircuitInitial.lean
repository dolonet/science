import Grid.ClosedGraphTests

/-! Initial tableau lookup on a physical input tape, including the
blank cell carrying the head when the input string is empty. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot Program cp sub graphTest)

def initialAt (M : Complexity.CookTableau.Machine q a r) (enc : Bool → Fin a)
    (bits : List Bool) (T position : ℕ) : Fin (alphabetSize q a) :=
  cellIndex q a
    (((if position < T then none else bits.get? (position-T)).map enc).getD M.blank,
      if position = T then some M.start else none)

private def readSymbol (index : Option Bool → ℕ) : Graph.Program :=
  .branch (.endmark .input) (install 37 (index none))
    (.branch (.bit .input) (install 37 (index (some true))) (install 37 (index (some false))))

private theorem read_symbol_eval (t : Tape) (w : ℕ) (v : Values 96)
    (index : Option Bool → ℕ) (h : ∀ b, index b < 2^w) :
    Changes (readSymbol index) t w v [] (Function.update v 37 (index t.right.head?)) := by
  cases ht : t.right with
  | nil =>
    exact Eval.yes (show t.endmark = true by simp [Tape.endmark,ht]) (install_changes t w v 37 (index none) (h none))
  | cons b tail =>
    apply Eval.no (b := .endmark .input)
    · change t.endmark = false
      simp [Tape.endmark,ht]
    · cases b
      · exact Eval.no (show t.bit = false by simp [Tape.bit,ht]) (install_changes t w v 37 (index (some false)) (h _))
      · exact Eval.yes (show t.bit = true by simp [Tape.bit,ht]) (install_changes t w v 37 (index (some true)) (h _))

def initialTouched : List Slot := [36,37,40,89,90,93,94]

theorem initialSymbol_eval (M : Complexity.CookTableau.Machine q a r) (enc : Bool → Fin a)
    (bits : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (hF : v 40 < 2) (hS : alphabetSize q a ≤ 2^w) (i T : ℕ)
    (hi : v 26 = i) (hT : v 2 = T) :
    ∃ z, Fits z w ∧ z 37 = (initialAt M enc bits T i).val ∧ z 40 < 2 ∧
      (∀ j, j ∉ initialTouched → z j = v j) ∧ Changes (initialSymbol M enc) (.start bits) w v [] z := by
  let src := Grid.Closed.Tape.start bits
  let sym (head : Bool) (b : Option Bool) : ℕ :=
    (cellIndex q a ((b.map enc).getD M.blank,if head then some M.start else none)).val
  have hFit (head : Bool) (b : Option Bool) : sym head b < 2^w :=
    (cellIndex q a ((b.map enc).getD M.blank,if head then some M.start else none)).isLt.trans_le hS
  obtain ⟨u,⟨hu,hu40,huK⟩,huE⟩ :=
    graphTest.checkLT_changes src w v hv hw hF (a:=26) (b:=2) (by decide) (by decide)
  have he : u 40 = (decide (i<T)).toNat := by simpa [hi,hT,Graph.graphTest] using hu40
  have h40 : u 40 < 2 := he.symm ▸ flag_lt_two _
  have hBar (j : Slot) (hj : j ∉ initialTouched) : u j = v j := by
    apply huK j
    intro k h
    apply hj
    rw [h]
    fin_cases k <;> decide
  by_cases h : i<T
  · let z := Function.update u 37 (sym false none)
    have hz := updates_fit hu 37 _ (hFit false none)
    have hZE := install_changes src w u 37 _ (hFit false none)
    have hn : i ≠ T := by omega
    refine ⟨z,hz,by simp [z,initialAt,h,hn,sym],by simpa [z] using h40,?_,huE.seq ?_⟩
    · intro j hj
      have hh : j ≠ 37 := fun e => hj (e.symm ▸ (by decide : (37 : Slot) ∈ initialTouched))
      simpa [z,hh] using hBar j hj
    · exact branch_flag src w u hw 40 true (by simpa [h] using he) _ _ hZE
  · let a := Function.update u 36 (u 26)
    let b := Function.update (Function.update a 36 (a 36-a 2)) 90 0
    have ha := updates_fit hu 36 _ (hu 26)
    have hb := updates_fit (updates_fit ha 36 _ ((Nat.sub_le (a 36) (a 2)).trans_lt (ha 36))) 90 0 (Nat.two_pow_pos w)
    have hb36 : b 36 = i-T := by simp [a,b,huK 26 (by decide),huK 2 (by decide),hi,hT]
    have haE := Graph.cp_changes src w u 36 26
    have hbE := subFrom_changes src w a ha (i:=36) (j:=2) (k:=90) (by decide) (by decide)
    let t := Grid.Closed.Tape.walkRight (i-T) src
    let d := Function.update b 89 0
    have hd := updates_fit hb 89 0 (Nat.two_pow_pos w)
    have hDE := seekInputBy_eval src w b hb (src:=36) (scratch:=89) (by decide)
    have hD : Eval (seekInputBy 36 89) (bank src w b) [] (bank t w d) := by
      simpa only [src,Grid.Closed.Tape.start_bits,hb36] using hDE
    have hAddress : d 36 = i-T := by simpa [d] using hb36
    have hAt : (t.right.head?) = bits.get? (i-T) := Grid.Closed.Tape.walkRight_start ..
    have hPos : d 36 = 0 ↔ i = T := by rw [hAddress]; omega
    let top := i=T
    let z := Function.update d 37 (sym (decide top) t.right.head?)
    have hz : Fits z w := updates_fit hd 37 _ (hFit (decide top) t.right.head?)
    have hr : Eval (rewind .input) (bank t w z) [] (bank src w z) := by
      have ht : t.bits = bits := by
        simp [t,src,Grid.Closed.Tape.start,Grid.Closed.Tape.walkRight_layout,Grid.Closed.Tape.bits]
      simpa [Head.get,bank,ht,src] using rewind_eval (bank t w z) .input
    have hZ : Changes (ifZero 36 (readSymbol (sym true)) (readSymbol (sym false))) t w d [] z := by
      apply ifZero_changes t w d hd
      by_cases hI : i=T
      · rw [if_pos (hPos.mpr hI)]
        simpa [z,top,hI] using read_symbol_eval t w d (sym true) (hFit true)
      · rw [if_neg (fun e => hI (hPos.mp e))]
        simpa [z,top,hI] using read_symbol_eval t w d (sym false) (hFit false)
    refine ⟨z,hz,?_,?_,?_,huE.seq ?_⟩
    · by_cases hI : i=T <;> simp [z,initialAt,h,hI,top,sym,hAt]
    · simpa [z,d,b,a] using h40
    · intro j hj
      simp only [initialTouched,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      have hh := hBar j (by simpa only [initialTouched,List.mem_cons,List.not_mem_nil,or_false,not_or] using hj)
      simpa [z,d,b,a,hj.1,hj.2.1,hj.2.2.2.1,hj.2.2.2.2.1] using hh
    · exact branch_flag src w u hw 40 false (by simpa [h] using he) _ _ (haE.seq (hbE.seq (hD.seq (hZ.seq hr))))

theorem initialAt_band {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M)
    (enc : Bool → Fin a) (bits : List Bool) (T : ℕ) (i : Fin (band (bits.map enc).length T)) :
    initialAt M enc bits T i.val = (D.bandModel (bits.map enc) T).initial i := by
  unfold initialAt
  change _ = cellIndex q a (cell (M.initial (bits.map enc)) ((i.val : ℤ)-T))
  congr 1
  unfold cell Machine.initial initialTape
  dsimp only
  have H : (0 = (i.val : ℤ)-T) ↔ i.val = T := by omega
  by_cases hi : i.val<T
  · have hJ : ¬ (0 : ℤ) ≤ (i.val : ℤ)-T := by omega
    have hK : i.val ≠ T := by omega
    simp [hi,hJ,hK,H]
  · have hJ : (0 : ℤ) ≤ (i.val : ℤ)-T := by omega
    have hK : ((i.val : ℤ)-T).toNat = i.val-T := Int.toNat_sub ..
    simp [hi,hJ,hK,H,List.get?_map]

end Grid.Closed.Circuit
