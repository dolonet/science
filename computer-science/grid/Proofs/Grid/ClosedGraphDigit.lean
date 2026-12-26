import Grid.ClosedGraphInput
import Grid.ClosedLoop

/-! Read any of the three work-cell fields used by the closed graph
edge test. The requested cell is a base-alphabet digit, found from
one power and two actual bounded-word divisions. -/
namespace Grid.Closed.Graph
open Register Code Macro

def digitQuery : Fin 3 → Slot × Slot × Slot := ![(35,29,28),(36,29,22),(37,33,22)]
def digitClobbered (dst : Slot) : List Slot := [dst,38,39,43,44,81,82,83,84,85,87,88,90,92,93,94]

private instance (i : Slot) : Decidable (freshDivide i) := by unfold freshDivide; infer_instance

private theorem divide_mem (i : Fin 7) (dst : Slot) : divideBank.slot i ∈ digitClobbered dst := by
  have h : ∀ i : Fin 7, divideBank.slot i ∈ ([38,39,43,44,81,82,83,84,85,87,88,90,92,93,94] : List Slot) := by decide
  exact List.mem_cons_of_mem dst (h i)

private theorem power_mem (i : Fin 6) (dst : Slot) : powerSlots 39 i ∈ digitClobbered dst := by
  have h : ∀ i : Fin 6, powerSlots 39 i ∈ ([38,39,43,44,81,82,83,84,85,87,88,90,92,93,94] : List Slot) := by decide
  exact List.mem_cons_of_mem dst (h i)

theorem digit_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (f : Fin 3) (hf : v 92 < 2) :
    let (dst,tape,index) := digitQuery f
    let power := v 5^(v 6-1-v index)
    power < 2^w → ∃ z : Values 96, Fits z w ∧ z 92 < 2 ∧
      z dst = (v tape/power)%v 5 ∧
      (∀ j, j ∉ digitClobbered dst → z j = v j) ∧ Changes (digit dst tape index) input w v [] z := by
  let dst := (digitQuery f).1
  let tape := (digitQuery f).2.1
  let index := (digitQuery f).2.2
  let power := v 5^(v 6-1-v index)
  change power < 2^w → ∃ z : Values 96, Fits z w ∧ z 92 < 2 ∧ z dst = (v tape/power)%v 5 ∧
    (∀ j, j ∉ digitClobbered dst → z j = v j) ∧ Changes (digit dst tape index) input w v [] z
  intro hpow
  have hIR : index ≠ 90 := by fin_cases f <;> decide
  have hIT : index ≠ 38 := by fin_cases f <;> decide
  have hTape : tape ∉ digitClobbered dst := by fin_cases f <;> decide
  have hD : freshDivide dst := by fin_cases f <;> decide
  have hDt : 44 ≠ dst := by fin_cases f <;> decide
  let a := Function.update v 38 (v 6)
  let b := Function.update a 38 (a 38-1)
  let c := Function.update (Function.update b 38 (b 38-b index)) 90 0
  have ha := updates_fit hv 38 _ (hv 6)
  have hb : Fits b w := updates_fit ha 38 _ ((Nat.sub_le ..).trans_lt (ha 38))
  have hc : Fits c w := updates_fit (updates_fit hb 38 _ ((Nat.sub_le ..).trans_lt (hb 38))) 90 _ (Nat.two_pow_pos w)
  have hBody := subFrom_changes input w b hb (i := 38) (j := index) (k := 90) (by decide) hIR
  have hC : c 5^c 38 = power := by simp [a,b,c,hIR,hIT,power]
  obtain ⟨d,hd,hdP,hdK,hdE⟩ := pow_changes input w c hc hw (i := 39) (a := 5) (b := 38)
    (by decide) (by decide) (by decide) (by decide) (hC ▸ hpow)
  have hD39 : d 39 = power := hdP.trans hC
  have hD92 : d 92 = v 92 := by rw [hdK 92 (by decide)]; simp [a,b,c]
  have hDT : d tape = v tape := by
    rw [hdK tape (fun j => fun e => hTape (e ▸ power_mem j dst))]
    have hb' : tape ≠ 38 := by intro e; exact hTape (e.symm ▸ (by simp [digitClobbered] : (38 : Slot) ∈ digitClobbered dst))
    have hc' : tape ≠ 90 := by intro e; exact hTape (e.symm ▸ (by simp [digitClobbered] : (90 : Slot) ∈ digitClobbered dst))
    simp [a,b,c,hb',hc']
  have hDF : d 92 < 2 := hD92.symm ▸ hf
  have hTf : freshDivide tape := fun j e => hTape (e ▸ divide_mem j dst)
  obtain ⟨e,he,heQ,_,heF,heK,heE⟩ := div_changes input w d hd hw (q := 43) (rt := 44) (a := tape) (b := 39)
    (by decide) (by decide) hTf (by decide) (by decide) hDF
  have he5 : e 5 = v 5 := by rw [heK _ (by decide) (by decide) (by decide),hdK 5 (by decide)]; simp [a,b,c]
  obtain ⟨z,hz,_,hzR,hzF,hzK,hzE⟩ := div_changes input w e he hw (q := 44) (rt := dst) (a := 43) (b := 5)
    (by decide) hD (by decide) (by decide) hDt heF
  rw [heQ,hDT,hD39,he5] at hzR
  refine ⟨z,hz,hzF,hzR,?_,?_⟩
  · intro j hj
    have hb' : j ≠ 38 := by intro e; exact hj (e.symm ▸ (by simp [digitClobbered] : (38 : Slot) ∈ digitClobbered dst))
    have hc' : j ≠ 90 := by intro e; exact hj (e.symm ▸ (by simp [digitClobbered] : (90 : Slot) ∈ digitClobbered dst))
    have h44 : j ≠ 44 := by intro e; exact hj (e.symm ▸ (by simp [digitClobbered] : (44 : Slot) ∈ digitClobbered dst))
    have h43 : j ≠ 43 := by intro e; exact hj (e.symm ▸ (by simp [digitClobbered] : (43 : Slot) ∈ digitClobbered dst))
    have hDst : j ≠ dst := by intro e; exact hj (e.symm ▸ List.mem_cons_self _ _)
    have hF : freshDivide j := fun k e => hj (e ▸ divide_mem k dst)
    rw [hzK j hF h44 hDst,heK j hF h43 h44,hdK j (fun k e => hj (e ▸ power_mem k dst))]
    simp [a,b,c,hb',hc']
  · exact (cp_changes input w v 38 6).seq ((dec_changes input w a ha 38).seq
      (hBody.seq (hdE.seq (heE.seq hzE))))

end Grid.Closed.Graph
