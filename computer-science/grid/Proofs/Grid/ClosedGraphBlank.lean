import Grid.ClosedGraphLayout

/-! Fill the encoded initial work tape with exactly one blank digit
per work cell, without ever storing the uncompressed tape. -/
namespace Grid.Closed.Graph
open Register Code Macro CircuitTape

def blankStep : Program := mul 48 48 5 ≫ₛ add 48 46 ≫ₛ dec 47

def blankTouched : List Slot := [47,48,87,88,90]

private theorem blank_iterations (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (a z done remaining N : ℕ) (hA : v 5 = a) (hB : v 46 = z) (hC : v 47 = remaining)
    (hD : v 48 = blankWord a z done) (hz : z < a) (hN : done+remaining ≤ N) (hF : a^N < 2^w) :
    ∃ u, Fits u w ∧ u 47 = 0 ∧ u 48 = blankWord a z (done+remaining) ∧
      (∀ j, j ∉ blankTouched → u j = v j) ∧ Iterations 47 blankStep (bank input w v) [] (bank input w u) := by
  induction remaining generalizing v done with
  | zero =>
    exact ⟨v,hv,hC,hD,fun _ _ => rfl,.stop (bank_AtWord ..) (by rwa [digits_value _ _ (hv 47)])⟩
  | succ rem ih =>
    have hpos : 0 < a := (Nat.zero_le _).trans_lt hz
    have htotal : blankWord a z (done+1) < 2^w :=
      (blankWord_lt a z _ hz).trans_le ((Nat.pow_le_pow_right hpos (by omega)).trans hF.le)
    have hmul : v 48*v 5 < 2^w := by
      rw [hA,hD]
      exact (Nat.le_add_right (blankWord a z done*a) z).trans_lt htotal
    obtain ⟨b,hb,hb48,hbK,hbE⟩ := times_changes input w v hv (dst:=48) (lhs:=48) (rhs:=5)
      (saved:=87) (count:=88) (scratch:=90)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hmul
    have hB46 := hbK 46 (by decide) (by decide) (by decide) (by decide)
    have hB47 := hbK 47 (by decide) (by decide) (by decide) (by decide)
    have ha : b 48+b 46 < 2^w := by rwa [hb48,hB46,hA,hB,hD]
    let c := Function.update (Function.update b 48 (b 48+b 46)) 90 0
    have hc := updates_fit (updates_fit hb 48 _ ha) 90 0 (Nat.two_pow_pos w)
    have hcE := addFrom_changes input w b hb (i:=48) (j:=46) (k:=90) (by decide) (by decide) ha
    let d := Function.update c 47 (c 47-1)
    have hd : Fits d w := updates_fit hc 47 _ ((Nat.sub_le (c 47) 1).trans_lt (hc 47))
    have hdE := dec_changes input w c hc 47
    have hd5 : d 5 = a := by
      simpa [d,c,hA] using hbK 5 (by decide) (by decide) (by decide) (by decide)
    have hd46 : d 46 = z := by simp [d,c,hB46,hB]
    have hd47 : d 47 = rem := by simp [d,c,hB47,hC]
    have hd48 : d 48 = blankWord a z (done+1) := by simp [d,c,hb48,hB46,hB,hA,hD,blankWord]
    obtain ⟨u,hu,hu47,hu48,huK,huE⟩ := ih d hd (done+1) hd5 hd46 hd47 hd48 (by omega)
    refine ⟨u,hu,hu47,?_,?_,.step (bank_AtWord ..) ?_ (hbE.seq (hcE.seq hdE)) huE⟩
    · simpa [Nat.add_right_comm] using hu48
    · intro j hj
      simp only [blankTouched,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      rw [huK j (by simpa only [blankTouched,List.mem_cons,List.not_mem_nil,or_false,not_or] using hj)]
      simpa [d,c,hj.1,hj.2.1,hj.2.2.2.2] using
        hbK j hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
    · rw [digits_value _ _ (hv 47),hC]
      omega

theorem blank_repeat_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (a z n : ℕ) (hA : v 5 = a) (hB : v 46 = z) (hC : v 47 = n) (hD : v 48 = 0)
    (hz : z < a) (hF : a^n < 2^w) :
    ∃ u, Fits u w ∧ u 47 = 0 ∧ u 48 = blankWord a z n ∧
      (∀ j, j ∉ blankTouched → u j = v j) ∧
      Changes (repeatPositive 47 blankStep) input w v [] u := by
  obtain ⟨u,hu,hu47,hu48,huK,huE⟩ := blank_iterations input w v hv a z 0 n n hA hB hC hD hz (by omega) hF
  exact ⟨u,hu,hu47,by simpa only [zero_add] using hu48,huK,huE.eval⟩

end Grid.Closed.Graph
