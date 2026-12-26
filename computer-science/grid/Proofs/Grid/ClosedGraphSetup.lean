import Grid.ClosedGraphConfigureRun

/-! The ordinary graph machine reaches the prepared register bank
from its initial frame. All model parameters are derived from the
original input length, without an externally supplied word size. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

private theorem literal_bits_uses (i j : Fin r) (bits : List Bool) (h : i ≠ j) :
    (installBits j bits).uses i = false := by
  induction bits with
  | nil => rfl
  | cons _ t ih => simp [installBits,Code.uses,put,move,Atom.uses,Head.uses,h,ih]

theorem configure_without_measure (M : LogGraph.Machine q a) : (configure M).uses 0 = false := by
  simp [configure,graphParams,graphStart,Assign.before,Assign.executable,Assign.command,blankStep,
    Code.uses,repeatPositive,seekOne,rewind,ifZero,subUsing,addUsing,subStep,addStep,fillLeft,
    carry,bumpFixed,cp,dec,inc,add,sub,mul,pow,Macro.times,exponent,erase,copyLimited,copy,copyTail,
    copyBit,decrement,addFrom,subFrom,put,move,Atom.uses,Head.uses,Test.uses,
    literal_bits_uses 0 _ _ (by decide : (0 : Slot) ≠ 4),literal_bits_uses 0 _ _ (by decide : (0 : Slot) ≠ 5),
    literal_bits_uses 0 _ _ (by decide : (0 : Slot) ≠ 46),literal_bits_uses 0 _ _ (by decide : (0 : Slot) ≠ 48),
    literal_bits_uses 0 _ _ (by decide : (0 : Slot) ≠ 7)]

theorem width_count_fits (M : LogGraph.Machine q a) (bits : List Bool) :
    Fits (BootValues bits) (initialWidth M bits.length) := by
  let k := (bits.length+2).size
  let w := initialWidth M bits.length
  have hkw : k ≤ w := Nat.le_mul_of_pos_left k (Nat.lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_left 24 _))
  have hNF : bits.length+2 < 2^w := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hkw)
  have hKF : k < 2^w := ((width_size bits.length).symm.trans_le (logWidth_le_input bits.length)).trans_lt hNF
  have hMask : 2^k-1 < 2^w := (by have := Nat.two_pow_pos k; omega : 2^k-1 < 2^k).trans_le
    (Nat.pow_le_pow_right (by decide) hkw)
  intro j
  change (if j = 1 then bits.length+2 else if j = 2 then bits.length+1 else if j = 3 then k
    else if j = 49 then 2^k-1 else 0) < 2^w
  split
  · exact hNF
  split
  · exact (Nat.le_succ _).trans_lt hNF
  split
  · exact hKF
  split
  · exact hMask
  · exact Nat.two_pow_pos w

theorem setup_eval (M : LogGraph.Machine q a) (bits : List Bool) :
    let w := initialWidth M bits.length
    ∃ z, Fits z w ∧ Configured M bits.length z ∧
      (∀ j, j ∉ configureTouched → z j = BootValues bits j) ∧
      Eval (setup M) (initialStore 0 (scale M) bits) [] (paddedBank bits w z) := by
  let w := initialWidth M bits.length
  have hHeader : vertexCount M bits.length+3+((signedRecords M bits.get).bind rawRecord).length+5 < 2^w :=
    header_fits M bits
  have hRows : vertexCount M bits.length+3 < 2^w := by omega
  have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at hRows; omega)
  have H := mainBounds M bits.length w hRows
  obtain ⟨z,hz,hzC,hzK,hzE⟩ := configure_changes M bits w hw H (BootValues bits) (width_count_fits M bits)
    (fun _ _ => rfl)
  exact ⟨z,hz,hzC,hzK,setup_join M (setupLength_eval M bits)
    (Code.Eval.keep hzE 0 (.start (shortWord bits)) (configure_without_measure M))⟩

end Grid.Closed.Graph
