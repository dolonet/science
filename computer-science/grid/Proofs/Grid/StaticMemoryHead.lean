import Grid.StaticMemorySnapshot

/-! Absolute witness-head positions. The binary verifier does not
need to scan the entire witness to establish this bound. A head may
stop at the end of a truncated witness. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost
open Dispatch (Mark Stack Machine)
open Grid.Physical.Live (probeWidth bound_fits)
variable {a b d B m t : ℕ}

theorem leaf_head (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) :
    ∃ j ≤ callWitnessBits m e, (perform A v (service A e k) u r s p).value.2 = s.drop j := by
  cases p with
  | consult st fam => exact ⟨callWitnessBits m e,le_rfl,localCall_suffix (reply A u.asSub st fam) e s⟩
  | refs z l p | narrow z l =>
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [perform,enterRead_value]
    rfl
  | equal x y =>
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [perform]
    rfl
  | _ => exact ⟨0,Nat.zero_le _,rfl⟩

theorem tick_head (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (q : Focus m t) (s : Machine B) :
    ∃ j ≤ callWitnessBits m e, (meterStep A v (service A e k) q s).value.2 = s.2.drop j := by
  rcases s with ⟨r|⟨r,x⟩,s⟩
  · simp only [meterStep]
    cases (locateRead A q r).value with
    | none => exact ⟨0,Nat.zero_le _,rfl⟩
    | some p => exact leaf_head A v e k p.env r s p.script
  · exact ⟨0,Nat.zero_le _,rfl⟩

theorem count_head (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (q : Focus m t) (i : ℕ) (s : Machine B) (n : ℕ) :
    ∃ j ≤ i*callWitnessBits m e, (count A v (service A e k) q i s n).value.2 = s.2.drop j := by
  induction i generalizing s n with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ i ih =>
    rw [count]
    split
    · exact ⟨0,Nat.zero_le _,rfl⟩
    obtain ⟨j,hj,hstep⟩ := tick_head A v e k q s
    obtain ⟨r,hr,hstate⟩ := ih (meterStep A v (service A e k) q s).value
      (n+(meterStep A v (service A e k) q s).reads)
    refine ⟨r+j,?_,hstate.trans (by rw [hstep,List.drop_drop])⟩
    rw [Nat.succ_mul i (callWitnessBits m e)]
    exact Nat.add_le_add hr hj

theorem absolute_head (A : Input B d m t) (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ)
    (hi : i ≤ Dispatch.steps A.bits.length P.grade) :
    ∃ pos ≤ 2*Wire.certificateLimit A.bits.length P.grade,
      pos ≤ w.length ∧ (prefixCost A P w i).value.2 = w.drop pos := by
  obtain ⟨j,hj,he⟩ := count_head A [] P.engine (sizeCode P.root) (first P.root) i (.enter [],w) 0
  let pos := min j w.length
  refine ⟨pos,?_,min_le_right ..,?_⟩
  · let M := A.bits.length
    have hb := span_bound P.engine (A.cells.trans ht.1)
    have hmul := Nat.mul_le_mul hi hb
    have hx : Dispatch.steps M P.grade*Live.witnessCap M ≤ 2*Wire.certificateLimit M P.grade := by
      change 2*(M+4)^P.grade*((2*M+4)*(4*M+3)) ≤ 2*(((2*M+4)*(4*M+3))*(M+4)^P.grade)
      exact le_of_eq (by ring)
    have hpos : pos ≤ 2*Wire.certificateLimit M P.grade := (min_le_left ..).trans (hj.trans (hmul.trans hx))
    exact hpos
  · change (count A [] (service A P.engine (sizeCode P.root)) (first P.root) i (.enter [],w) 0).value.2 = w.drop pos
    rw [he]
    by_cases h : j ≤ w.length
    · rw [show pos = j from min_eq_left h]
    · rw [show pos = w.length from min_eq_right (Nat.le_of_not_ge h),List.drop_eq_nil_of_le le_rfl,
        List.drop_eq_nil_of_le (Nat.le_of_not_ge h)]

end Grid.Physical.Static.Memory
