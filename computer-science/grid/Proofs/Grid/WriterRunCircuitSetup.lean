import Grid.WriterRunALU

/-! Setup for the uniform circuit writer. Each clock and layout word is
computed by the same ALU later used in the gate and output callbacks. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Program

def layoutProgram (w S c degree n : ℕ) : Program w (Option (Layout w)) :=
  let one := RegLocal.word w 1
  let two := RegLocal.word w 2
  let n₀ := RegLocal.word w n
  let S₀ := RegLocal.word w S
  let slots₀ := RegLocal.word w (slots S)
  let c₀ := RegLocal.word w c
  bindOption (save [n₀,S₀,slots₀,c₀,one,two] (ALU.add n₀ one)) (fun base =>
  bindOption (save [n₀,S₀,slots₀,c₀,one,two] (ALU.powLoop base degree one)) (fun elapsed =>
  bindOption (save [n₀,S₀,slots₀,one,two] (ALU.mul c₀ elapsed)) (fun T =>
  bindOption (save [n₀,S₀,slots₀,T,one,two] (ALU.add T T)) (fun twice =>
  bindOption (save [n₀,S₀,slots₀,T,one,two] (ALU.add n₀ twice)) (fun band₁ =>
  bindOption (save [n₀,S₀,slots₀,T,one,two] (ALU.add band₁ one)) (fun B =>
  bindOption (save [n₀,S₀,slots₀,T,B,one,two] (ALU.add T one)) (fun T₁ =>
  bindOption (save [n₀,S₀,slots₀,T,B,T₁,one,two] (ALU.mul S₀ slots₀)) (fun stride₁ =>
  bindOption (save [n₀,S₀,slots₀,T,B,T₁,one,two] (ALU.mul B stride₁)) (fun layer =>
  bindOption (save [n₀,S₀,slots₀,T,B,one,two] (ALU.mul T₁ layer)) (fun body =>
  bindOption (save [n₀,S₀,slots₀,T,B,body,one,two] (ALU.mul B S₀)) (fun final₁ =>
  bindOption (save [n₀,S₀,slots₀,T,B,body,two] (ALU.add final₁ one)) (fun final =>
  bindOption (save [n₀,S₀,slots₀,T,B,body,two] (ALU.add body final)) (fun together =>
  bindOption (save [n₀,S₀,slots₀,T,B,body] (ALU.add two together)) (fun m =>
  .done (some ⟨n₀,S₀,slots₀,T,B,body,m⟩)))))))))))))))

private theorem done_value {w : ℕ} {α : Type} (a : α) :
    (Program.done (w:=w) a).value = a := rfl

set_option maxHeartbeats 500000 in
theorem layoutProgram_value (w S c degree n : ℕ) :
    (layoutProgram w S c degree n).value = Grid.CircuitRun.layout w S c degree n := by
  simp only [layoutProgram,Grid.CircuitRun.layout,value_bindOption,value_save,ALU.add_value,
    ALU.mul_value,ALU.powLoop_value,RegLocal.word_eq,Bind.bind,done_value]

set_option maxHeartbeats 1500000 in
theorem layoutProgram_within (w S c degree n : ℕ) :
    Within (layoutProgram w S c degree n) (16*w+1) := by
  unfold layoutProgram
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro base _
  apply bindOption_within (widen (save_within _ (ALU.powLoop_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro elapsed _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro T _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro twice _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro band₁ _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro B _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro T₁ _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro stride₁ _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro layer _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro body _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro final₁ _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro final _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro together _
  apply bindOption_within (widen (save_within _ (ALU.add_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro m _
  exact widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Circuit
