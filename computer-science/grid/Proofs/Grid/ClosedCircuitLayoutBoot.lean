import Grid.ClosedCircuitLayout
import Grid.ClosedBootWords
import Grid.LBankBoot

/-! Lift the setup arithmetic under the untouched bootstrap tape.
The width and initial length are produced by actual input scans. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit CircuitRun CircuitTape Complexity.CookTableau
open Graph (Slot Assign MainEq mathScratch shortWord paddedBank)

abbrev physicalWidth {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (n : ℕ) := scale P*(n+2).size

theorem control_fits {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (n : ℕ) :
    controlBound (alphabetSize q a) P.coefficient P.degree n < 2 ^ physicalWidth P n :=
  (capacity_fits _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ _).trans (allocation_margin P n)))

private theorem install_bits_uses (i : Slot) (hi : (0 : Slot) ≠ i) (bits : List Bool) :
    (installBits i bits).uses 0 = false := by
  induction bits with
  | nil => rfl
  | cons _ l ih => simp [installBits,Code.uses,put,move,Atom.uses,Head.uses,hi,ih]

theorem parameters_preserve_boot (S c d : ℕ) : (Assign.executable (parameters S c d)).uses 0 = false := by
  simp [parameters,Assign.executable,Assign.command,Code.uses,Graph.cp,Graph.dec,Graph.inc,
    Graph.add,Graph.mul,Graph.pow,Macro.times,exponent,erase,copyLimited,copy,copyTail,copyBit,
    decrement,bumpFixed,addFrom,subFrom,repeatPositive,seekOne,rewind,ifZero,subUsing,addUsing,
    subStep,addStep,fillLeft,carry,put,move,Atom.uses,Head.uses,Test.uses,install,
    install_bits_uses 4 (by decide),install_bits_uses 5 (by decide),install_bits_uses 47 (by decide),
    install_bits_uses 15 (by decide),install_bits_uses 24 (by decide)]

private theorem padded_set (bits : List Bool) (w : ℕ) (v : Values 96) (j : Slot) (h : j ≠ 0) (n : ℕ) :
    (paddedBank bits w v).setHead (.work j) (.start (digits w n)) =
      paddedBank bits w (Function.update v j n) := by
  change ((bank _ _ _).setHead (.work 0) _).setHead (.work j) _ = (bank _ _ _).setHead (.work 0) _
  rw [Store.setHead_comm _ (.work 0) (.work j) _ _ (fun e => h (Head.work.inj e).symm),bank_set]

theorem copy_length (x : List Bool) (w : ℕ) (h : (x.length+2).size ≤ w) :
    Eval (copyShort 0 1) (paddedBank x w (fun _ => 0)) [] (paddedBank x w (seed x.length)) := by
  let bits := shortWord x
  let v : Values 96 := fun _ => 0
  have hw : bits.length ≤ w := (bootstrap_digits x).2.trans_le h
  have hd : bits ++ List.replicate (w-bits.length) false = digits w (x.length+2) := by
    apply digits_of_value
    · simp [Nat.add_sub_of_le hw]
    · exact (little_pad _ _).trans (bootstrap_digits x).1
  have H := copyShort_eval (bank (.start x) w v) (i:=0) (j:=1) (by decide) bits (digits w (v 1))
    (by simpa using hw)
  simp only [digits_length,hd] at H
  change Eval (copyShort 0 1) ((paddedBank x w v).setHead (.work 1) (.start (digits w (v 1)))) []
    ((paddedBank x w v).setHead (.work 1) (.start (digits w (x.length+2)))) at H
  simpa only [padded_set _ _ _ _ (by decide : (1 : Slot) ≠ 0),Function.update_eq_self,seed,v] using H

theorem setup_eval {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) :
    let S := alphabetSize q a
    let w := physicalWidth P x.length
    ∃ z, Fits z w ∧ Registers S P.coefficient P.degree x.length z ∧ InitialCounters z ∧
      Eval (setup S P.coefficient P.degree) (initialStore 0 (scale P) x) [] (paddedBank x w z) := by
  let S := alphabetSize q a
  let w := physicalWidth P x.length
  have hwS : 0 < scale P := by unfold scale; omega
  have hw₀ : (x.length+2).size ≤ w := Nat.le_mul_of_pos_left _ hwS
  have hw : 0 < w := (Nat.size_pos.mpr (by omega : 0 < x.length+2)).trans_le hw₀
  have hn : x.length+2 < 2^w := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hw₀)
  have hv : Fits (seed x.length) w := updates_fit (fun _ => Nat.two_pow_pos w) _ _ hn
  have hS : 0 < S := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hx := parameters_fit S P.coefficient P.degree x.length w hS (control_fits P x.length)
  obtain ⟨z,hz,hzR,hzE⟩ := Assign.execute (.start x) w hw (parameters S P.coefficient P.degree)
    (seed x.length) (seed x.length) hv (fun _ _ => rfl) hx
  have H := Code.Eval.keep hzE 0 (.start (shortWord x)) (parameters_preserve_boot ..)
  have hp : initialStore 0 (scale P) x = paddedBank x w (fun _ => 0) := LBank.initial_zero 0 _ _
  have hC : InitialCounters z := by
    simpa only [InitialCounters,hzR 23 (by decide),hzR 20 (by decide),hzR 50 (by decide),hzR 56 (by decide),
      hzR 40 (by decide),hzR 92 (by decide)]
      using parameters_counters S P.coefficient P.degree x.length
  refine ⟨z,hz,transfer_registers hzR (parameters_values S P.coefficient P.degree x.length),hC,?_⟩
  rw [hp,setup_sequence]
  exact (copy_length x w hw₀).seq H

end Grid.Closed.Circuit
